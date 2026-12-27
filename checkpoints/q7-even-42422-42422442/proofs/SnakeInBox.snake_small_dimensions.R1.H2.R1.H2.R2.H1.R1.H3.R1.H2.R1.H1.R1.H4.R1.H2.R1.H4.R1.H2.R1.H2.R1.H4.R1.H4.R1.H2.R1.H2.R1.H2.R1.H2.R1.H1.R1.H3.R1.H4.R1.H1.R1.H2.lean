import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s25433 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135001675037114412) (lf 57349) (lf 57349)) (node (lf 131404458762415) (lf 9371756733043346669614) (lf 131404458762415) (lf 131404458762415)) (node (lf 15973564558) (lf 1130538759554515012) (lf 15973564558) (lf 15973564558)) (node (lf 8523800663) (lf 1153055658313941062) (lf 8523800663) (lf 8523800663))) (node (node (lf 9597722763) (lf 94568469331996) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 9371954894725486215220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832738461) (lf 1153030365385375752) (lf 14832738461) (lf 14832738461)) (lf 141304224686273)) (node (node (lf 10182981059645083369476) (lf 1144000075715477532) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12684992669) (lf 9298167931624653324364) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 6493929535256949604372) (lf 7986798631) (lf 7986798631)) (lf 3391803)) (node (node (lf 125906229502117) (lf 138552156323916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1130522263658627092) (lf 1646665) (lf 1646665)) (node (lf 13503521126143666995246) (lf 972874282441506864) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3219847))) (node (node (node (lf 1597579) (lf 1080962877555081268) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 900815588623450158) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632900) (lf 1130531064315183192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815033) (lf 9003074076237361938520) (lf 7986815033) (lf 7986815033))) (node (node (lf 112710479093893) (lf 774704903452196892) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 8855355989767643299894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843843) (lf 6493992581253686394892) (lf 843843) (lf 843843)) (lf 3547567)) (node (node (lf 12282159251) (lf 112161729380396) (lf 12282159251) (lf 12282159251)) (node (lf 17114325175) (lf 1130484879457419272) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960349040712) (lf 9076590800270807924758) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211591)) (node (node (lf 1035927981061849222) (lf 783720898934194220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 137999715794980) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856716849) (lf 891813886658396216) (lf 62129856716849) (lf 62129856716849)) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 1080969474624847936) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 9298239972726016966702) (lf 16308936883) (lf 16308936883)) (node (lf 6510288981) (lf 1130538762373087342) (lf 6510288981) (lf 6510288981)) (lf 2072701)) (node (node (lf 1006739465) (lf 7084360458003596869660) (lf 1006739465) (lf 1006739465)) (node (lf 516147) (lf 9298077853035035983936) (lf 516147) (lf 516147)) (node (lf 8929278100447367282850) (lf 1153022669072302092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845)) (node (node (lf 237595) (lf 105565196386356) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 140754333794312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 1098968476817162276) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 90673421238059478307651596) (lf 7527136367765052981292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972888033719779464) (lf 1130534359494672422) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 141303419314353) (lf 1153056756886061112) (lf 141303419314353) (lf 141303419314353)) (lf 1080971123422527516))) (node (node (node (lf 4764917767) (lf 1080976073842098252) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 8265042163909842763828) (lf 134702591025317) (lf 134702591025317)) (node (lf 137453719142602) (lf 8707655911099364409352) (lf 137453719142602) (lf 137453719142602)) (lf 14093884496544902398014)) (node (node (lf 663561) (lf 864776895999770652) (lf 663561) (lf 663561)) (node (lf 4362575925) (lf 1008916274136907848) (lf 4362575925) (lf 4362575925)) (node (lf 16443613413) (lf 9002983962463372509196) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 12751913102) (lf 12885606464) (lf 12751913102) (lf 12751913102)) (node (lf 97926681115943859833552900) (lf 140754333827084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057823917) (lf 828759093828583472) (lf 132507057823917) (lf 132507057823917)) (lf 3244397)) (node (node (lf 8707709976289488486540) (lf 1008900880974118956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 1130512370469748792) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566549) (lf 9003056050843736145988) (lf 8389566549) (lf 8389566549)) (lf 1335380)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301994572759086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 819750795464851502) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 1130533262130511942) (lf 62128917192781) (lf 62128917192781)) (node (lf 65428660084791) (lf 1108004263508508752) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13624270987) (lf 109961632350236) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 1107960283043332104) (lf 8523620447) (lf 8523620447)) (lf 1157564759124345024)) (node (node (lf 10537312389) (lf 1144000075715493916) (lf 10537312389) (lf 10537312389)) (node (lf 4362592311) (lf 123151745466452) (lf 4362592311) (lf 4362592311)) (node (lf 15638257863) (lf 7969786154746709934100) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 1026915284114751620) (lf 16912449620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1130538756333289492) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735727) (lf 1107982273275887664) (lf 140203907735727) (lf 140203907735727)) (lf 3441021))) (node (node (node (lf 872488965) (lf 1008906383028650038) (lf 872488965) (lf 872488965)) (node (lf 132503030849709) (lf 9298077843139431333934) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426915254295) (lf 1130538760896692312) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852466233) (lf 9003074085033454960744) (lf 7852466233) (lf 7852466233))) (node (node (lf 918820095354028164) (lf 9297933718055750565916) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362543159) (lf 1135007169977679926) (lf 4362543159) (lf 4362543159)) (node (lf 1990885) (lf 6789194529629104635916) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 12416376969) (lf 98967723868206) (lf 12416376969) (lf 12416376969)) (node (lf 1581121) (lf 1130500272620437512) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 9076861016248450646038) (lf 131957033582820) (lf 131957033582820)) (lf 3391821)) (node (node (lf 11745468587) (lf 7527082324569524437036) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 1130534359360454692) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454063665) (lf 1098979471933440056) (lf 62129454063665) (lf 62129454063665)) (lf 878297595318222876))) (node (node (node (lf 11074183301) (lf 1144021520621748288) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579237) (lf 819754093865517108) (lf 31339638579237) (lf 31339638579237)) (node (lf 761883) (lf 140754334695542) (lf 761883) (lf 761883)) (lf 14020088513050138345532)) (node (node (lf 3288457225) (lf 8264952078723155656732) (lf 3288457225) (lf 3288457225)) (node (lf 1564861) (lf 1135012667535818816) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 9076680866765797359628) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 103914386137229) (lf 123157382692916) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 1130500272888872972) (lf 565315) (lf 565315)) (node (lf 68726792478765) (lf 9076861023945032040484) (lf 68726792478765) (lf 68726792478765)) (lf 3440993)) (node (node (lf 130303739125925) (lf 8855301941074556616748) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 1130504673351368752) (lf 1679563) (lf 1679563)) (node (lf 7986913395) (lf 9002902928456405270596) (lf 7986913395) (lf 7986913395)) (lf 1144021518205829148))) (node (node (node (lf 11208302727) (lf 123156241842260) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 8265060178308352278580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402717) (lf 828737103596027912) (lf 8389402717) (lf 8389402717)) (lf 141304358887615)) (node (node (lf 1543675923) (lf 9371810766343270563868) (lf 1543675923) (lf 1543675923)) (node (lf 4094074909) (lf 9298167929425630068808) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 9076861010750892507148) (lf 16443547813) (lf 16443547813)) (lf 3391797)) (node (node (lf 794689) (lf 139650862661696) (lf 794689) (lf 794689)) (node (lf 1026932878649893058) (lf 137998239399950) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104127393965) (lf 1153022671488221232) (lf 139104127393965) (lf 139104127393965)) (lf 3309935)) (node (node (lf 26941189316623) (lf 1144008871808516140) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 1130533261190987832) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664576181) (lf 1153055658179723332) (lf 139104664576181) (lf 139104664576181)) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 1135002774548742190) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 7379562416274619760686) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 140754334302278) (lf 7583965257) (lf 7583965257)) (node (lf 139654554599606) (lf 140753058463824) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 42334217674763) (lf 123155772080156) (lf 42334217674763) (lf 42334217674763)) (node (lf 135801968418967) (lf 9298023804341949300790) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288977) (lf 9076842994153359736840) (lf 6510288977) (lf 6510288977)) (lf 1157563658807279808)) (node (node (lf 810733704834072708) (lf 9298239962830412316700) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341879) (lf 1144052852273938516) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 9076861015148939018260) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 30239724199943) (lf 17046683734) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745223) (lf 1130533258909286422) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718383) (lf 9003074054247129382960) (lf 17114718383) (lf 17114718383)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 918839888039215168) (lf 2483134469) (lf 2483134469)) (node (lf 131953275027628) (lf 1135002771931168814) (lf 131953275027628) (lf 131953275027628)) (node (lf 103367511432038939215151126) (lf 1130537662458789992) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862694456) (lf 1153056760107286632) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 918828892453707908) (lf 7084333436405832597532) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639157) (lf 9371954895824997842998) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 8707655913298387664908) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 14563844233) (lf 112161863598126) (lf 14563844233) (lf 14563844233)) (node (lf 141300197744825) (lf 137997836746760) (lf 141300197744825) (lf 141300197744825)) (node (lf 131957033566408) (lf 9076590807967389319204) (lf 131957033566408) (lf 131957033566408)) (lf 3391829)) (node (node (lf 15772016811) (lf 8855247897879028072492) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 1130500274633703462) (lf 128107668906183) (lf 128107668906183)) (node (lf 141303419363565) (lf 9076770962947600744504) (lf 141303419363565) (lf 141303419363565)) (lf 900827138327379996))) (node (node (node (lf 1105927) (lf 109964249710664) (lf 1105927) (lf 1105927)) (node (lf 64325255864341) (lf 7527136372163099492404) (lf 64325255864341) (lf 64325255864341)) (node (lf 614427) (lf 8559919828922833928200) (lf 614427) (lf 614427)) (lf 9445872513900345131196)) (node (node (lf 5436219407) (lf 7084369465202851627036) (lf 5436219407) (lf 5436219407)) (node (lf 1564851) (lf 1144019866924793920) (lf 1564851) (lf 1564851)) (node (lf 7315693605) (lf 972854491232206860) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 120958896808084) (lf 112162400469046) (lf 120958896808084) (lf 120958896808084)) (node (lf 1663171) (lf 137998105182220) (lf 1663171) (lf 1663171)) (node (lf 68726792233005) (lf 9002803832771928522790) (lf 68726792233005) (lf 68726792233005)) (lf 3162467)) (node (node (lf 103915728511117) (lf 8265042159511796252716) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551710789) (lf 1130522265537675312) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 1044942872669454404) (lf 16443662515) (lf 16443662515)) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 1080987066810892384) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 98961818550324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820701) (lf 7969876220142187741192) (lf 6241820701) (lf 6241820701)) (lf 1148555360443678910)) (node (node (lf 12013723795) (lf 8265060165114212745244) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 1008918473160163404) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 1153056753933271052) (lf 7449944167) (lf 7449944167)) (lf 3408183)) (node (node (lf 1351843) (lf 123158724870216) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 1130534357884059662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298240007368015970476) (lf 8707746005082144538672) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3457393)) (node (node (lf 91277957943850287122169894) (lf 9372080991117006307372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464460) (lf 140754334187576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 138554908754100) (lf 1107994367903793222) (lf 138554908754100) (lf 138554908754100)) (lf 17046986878)))) (node (node (node (node (lf 1335431) (lf 900827139937992756) (lf 1335431) (lf 1335431)) (node (lf 4362477615) (lf 8265006131814288850990) (lf 4362477615) (lf 4362477615)) (node (lf 64327403610181) (lf 138004682096720) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 140753863868496) (lf 7986913385) (lf 7986913385))) (node (node (lf 42334217805837) (lf 6641602571436743295004) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 9371846809433940754486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589652184) (lf 1153055654153191432) (lf 140752589652184) (lf 140752589652184)) (lf 3350935)) (node (node (lf 10256777044238822162438) (lf 98967589650476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581247) (lf 9372081028500401651824) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 6494001593950499291158) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741)) (node (node (lf 10847144912192639614982) (lf 139654083887216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 1130500274499485732) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856946257) (lf 9076897059339120836656) (lf 62129856946257) (lf 62129856946257)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 105564055715904) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 1144009971320143918) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1130537662727225452) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 1153056760375722092) (lf 2072827) (lf 2072827))) (node (node (lf 11745222795) (lf 8264925057125391384604) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 918839882737614912) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 7969822179145682452492) (lf 1925315) (lf 1925315)) (lf 3375389)) (node (node (lf 118757323341960) (lf 131953073193006) (lf 118757323341960) (lf 118757323341960)) (node (lf 141300197728433) (lf 1130534357481406472) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906726059) (lf 972867685371740196) (lf 15906726059) (lf 15906726059)) (lf 3408215)) (node (node (lf 59926672416805) (lf 819749695819005996) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 137999850012710) (lf 119310502109321) (lf 119310502109321)) (node (lf 141303419363505) (lf 9003074058645175894072) (lf 141303419363505) (lf 141303419363505)) (lf 107212853395484))) (node (node (node (lf 4764803079) (lf 112161125466188) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 8855301945472603127860) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056413) (lf 9076437670186895654920) (lf 2056413) (lf 2056413)) (lf 2089087)) (node (node (lf 401421) (lf 8264961085922410414108) (lf 401421) (lf 401421)) (node (lf 2056371) (lf 9298239982621621616704) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 1098955282677628940) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 12751913102) (lf 139650191573046) (lf 12751913102) (lf 12751913102)) (node (lf 97926681115943860034904130) (lf 1130534357749841932) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132507057873069) (lf 9076861025044543668262) (lf 132507057873069) (lf 132507057873069)) (lf 3178857)) (node (node (lf 130304812884109) (lf 8855355984270085161004) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 1130537658700693552) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 140750642348100) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 13423108168))) (node (node (node (lf 1122313) (lf 1144037461594194016) (lf 1122313) (lf 1122313)) (node (lf 65424767508503) (lf 1008905279020646452) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305037) (lf 891787498379329544) (lf 15101305037) (lf 15101305037)) (lf 141304358904033)) (node (node (lf 46732801187861) (lf 85767679016988) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123837) (lf 1008918473160179788) (lf 16980123837) (lf 16980123837)) (node (lf 7986864231) (lf 1107963581578215438) (lf 7986864231) (lf 7986864231)) (lf 3522871)) (node (node (lf 1351717) (lf 13690896460) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 1130500273425743892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856929839) (lf 7969885249331675054128) (lf 62129856929839) (lf 62129856929839)) (lf 3424633)) (node (node (lf 105015240155303) (lf 810743596210094126) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681615) (lf 1130531062973005892) (lf 16040681615) (lf 16040681615)) (node (lf 2023543) (lf 9076843028238220197958) (lf 2023543) (lf 2023543)) (lf 878307491996762156))))) (node (node (node (node (node (lf 155653) (lf 1144021519279570988) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 7084369475098456277038) (lf 131403519221903) (lf 131403519221903)) (node (lf 15973531790) (lf 140754334285892) (lf 15973531790) (lf 15973531790)) (node (lf 8523800631) (lf 1044953867785797712) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476770955) (lf 95667980976156) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 9298239976024551850036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 972852292208951304) (lf 16980353181) (lf 16980353181)) (lf 141304224555201)) (node (node (lf 10182981059645553156100) (lf 1008892084881113116) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091053) (lf 9298239989218691383372) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 738671708118220820) (lf 6912794663) (lf 6912794663)) (lf 3473723)) (node (node (lf 125906229436549) (lf 139651667968076) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 1130531059751780372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 1044931877553176624) (lf 16175194347) (lf 16175194347)) (lf 3375485))) (node (node (node (lf 1335443) (lf 1135006073083625524) (lf 1335443) (lf 1335443)) (node (lf 7583703085) (lf 918829987267182638) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726248130400632852) (lf 1130533263338471512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986683961) (lf 9076861052532334362712) (lf 7986683961) (lf 7986683961))) (node (node (lf 112711552835717) (lf 774704903586414620) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515577) (lf 9298077847537477845046) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 738667310071709708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3383707)) (node (node (lf 10134659209) (lf 11543429164) (lf 10134659209) (lf 10134659209)) (node (lf 1564847) (lf 1130485978969063432) (lf 1564847) (lf 1564847)) (node (lf 132506789404873) (lf 828744800177422358) (lf 132506789404873) (lf 132506789404873)) (lf 3260743)) (node (node (lf 8486322024707295297670) (lf 8264925065921484406828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333810761) (lf 1130522264732368932) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722695761) (lf 9076689898154307928120) (lf 62129722695761) (lf 62129722695761)) (lf 774708756574732316))) (node (node (node (lf 10000375941) (lf 1135012670153392192) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 9372026949020989390894) (lf 16308953267) (lf 16308953267)) (node (lf 5973385289) (lf 140754334629998) (lf 5973385289) (lf 5973385289)) (lf 14020088513050675347548)) (node (node (lf 122893) (lf 7527082315773431414812) (lf 122893) (lf 122893)) (node (lf 516139) (lf 9371864829330008408128) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 882782498147827724) (lf 1876069) (lf 1876069)) (lf 3178785)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151792) (lf 1130484879725854732) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 68727060930667) (lf 1107975676206120996) (lf 68727060930667) (lf 68727060930667)) (lf 3318163)) (node (node (lf 97318390292645) (lf 864785692092792876) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044945627757707400) (lf 1130537658029604902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1153054011731837160) (lf 891820483728162884) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1134996726765027356))) (node (node (node (lf 4765048839) (lf 1135019269370642508) (lf 4765048839) (lf 4765048839)) (node (lf 134702591025301) (lf 9298059832039456702516) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 9002803816279254106120) (lf 1810525) (lf 1810525)) (lf 14093884496544365527102)) (node (node (lf 5436219401) (lf 864776896133988380) (lf 5436219401) (lf 5436219401)) (node (lf 4362575917) (lf 1080973869248577608) (lf 4362575917) (lf 4362575917)) (node (lf 15906676933) (lf 9076770938758344933388) (lf 15906676933) (lf 15906676933)) (lf 3506477)) (node (node (lf 532509) (lf 123158187999296) (lf 532509) (lf 532509)) (node (lf 125907840344261) (lf 1130504671069667342) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104396091597) (lf 7969822198936891752496) (lf 139104396091597) (lf 139104396091597)) (lf 3309933)) (node (node (lf 8707709974640019669132) (lf 1144008871808499756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 138001057972280) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389566517) (lf 9076843027138708570180) (lf 8389566517) (lf 8389566517)) (lf 1597524)))) (node (node (node (node (lf 1106053) (lf 864786796906020910) (lf 1106053) (lf 1106053)) (node (lf 7010555477762724118670) (lf 8264961095818015064110) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 1130534361642156102) (lf 6510223437) (lf 6510223437)) (node (lf 69826975031351) (lf 140751984590928) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 909820592747806859) (lf 112160655638556) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 135802102669479) (lf 7527136373262611120182) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604055) (lf 140746615816200) (lf 8523604055) (lf 8523604055)) (lf 1157564759124213952)) (node (node (lf 12147990677) (lf 8855446047466539712540) (lf 12147990677) (lf 12147990677)) (node (lf 4362592303) (lf 1080987063388209236) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 7969876226739257507860) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 1026919682161262724) (lf 15033172054) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 1130493676490096662) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194287) (lf 8560262124484747264048) (lf 16175194287) (lf 16175194287)) (lf 3473789))) (node (node (node (lf 1409359877) (lf 1080963977066709046) (lf 1409359877) (lf 1409359877)) (node (lf 132504104607919) (lf 95663283666990) (lf 132504104607919) (lf 132504104607919)) (node (lf 65426780905495) (lf 140754334449752) (lf 65426780905495) (lf 65426780905495)) (node (lf 7047159865) (lf 9076861061328427384936) (lf 7047159865) (lf 7047159865))) (node (node (lf 918828891447050372) (lf 9371720694350722990108) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543157) (lf 1008906378532274230) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 7231916387398939181068) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 14563860617) (lf 100067235512366) (lf 14563860617) (lf 14563860617)) (node (lf 4362575921) (lf 1130504670667014152) (lf 4362575921) (lf 4362575921)) (node (lf 1080992019110461640) (lf 747687703466000420) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357)) (node (node (lf 11611234443) (lf 810742496564248620) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 1130537657895387172) (lf 119310502125765) (lf 119310502125765)) (node (lf 13577312605488510795824) (lf 1107986671322398776) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 878301993364799516))) (node (node (node (lf 13221666949) (lf 918844286085726280) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 8264961099116549947444) (lf 31339638579221) (lf 31339638579221)) (node (lf 778315) (lf 6493884492663606050824) (lf 778315) (lf 778315)) (lf 114852565098911132447113276)) (node (node (lf 5435940873) (lf 8855247889082935050268) (lf 5435940873) (lf 5435940873)) (node (lf 1548467) (lf 1144019866924777536) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 891789697402585100) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 121506572181645) (lf 138550545711156) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 1130504670935449612) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 1153055656032239652) (lf 68727060930637) (lf 68727060930637)) (lf 3473761)) (node (node (lf 130303739125901) (lf 9298023798844391161900) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 1130511270421233712) (lf 1925323) (lf 1925323)) (node (lf 7986896947) (lf 9076689904751377694788) (lf 7986896947) (lf 7986896947)) (lf 11544059948))) (node (node (node (lf 13355786375) (lf 131952334995540) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 8855355988668131672116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321693) (lf 9076626821371245559816) (lf 6510321693) (lf 6510321693)) (lf 1153061709118619886)) (node (node (lf 10134659219) (lf 900805693153017884) (lf 10134659219) (lf 10134659219)) (node (lf 8389107765) (lf 9371954905720602493000) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 1153051256375050252) (lf 15369543845) (lf 15369543845)) (lf 3424565)) (node (node (lf 158336117375004) (lf 112163608428616) (lf 158336117375004) (lf 158336117375004)) (node (lf 918844288368394372) (lf 1130522263255973902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9298240007368016167116) (lf 882802289357127728) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342703)) (node (node (lf 61026184060967) (lf 8855446056262632734764) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 1130534360702631992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104664461493) (lf 972886377069412422) (lf 139104664461493) (lf 139104664461493)) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 1144021519413788718) (lf 1597573) (lf 1597573)) (node (lf 35737416622125) (lf 7527136368864564609070) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096337) (lf 138003205521488) (lf 7584096337) (lf 7584096337)) (node (lf 135805928259766) (lf 1099008059235991632) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3020136461) (lf 138548935098396) (lf 3020136461) (lf 3020136461)) (node (lf 135802505322663) (lf 9371810780636921724982) (lf 135802505322663) (lf 135802505322663)) (node (lf 12986944728738600517712) (lf 1153049057083326472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162371)) (node (node (lf 1237015) (lf 9372026939125384740892) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 1080987063388209238) (lf 8523341871) (lf 8523341871)) (node (lf 16577781959) (lf 1153052356423565332) (lf 16577781959) (lf 16577781959)) (lf 3178821)) (node (node (lf 10846928735012479320070) (lf 131956428636256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 1130534358420930582) (lf 48933166964745) (lf 48933166964745)) (node (lf 9372026984762366017710) (lf 9076861030542101807152) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408255))) (node (node (node (lf 4630618117) (lf 918841539252813888) (lf 4630618117) (lf 4630618117)) (node (lf 1080969475564880044) (lf 1144009971320127534) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1777753) (lf 1130538761970434152) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 9076870070726705397868) (lf 2056315) (lf 2056315))) (node (node (lf 1171471) (lf 7527055294175667142684) (lf 1171471) (lf 1171471)) (node (lf 12953526455) (lf 9298239977124063477814) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 9002803818478277361676) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 14564139157) (lf 11677630510) (lf 14564139157) (lf 14564139157)) (node (lf 141300197744817) (lf 1130522262853320712) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 828752496758816804) (lf 7449976939) (lf 7449976939)) (lf 3424597)) (node (node (lf 8633859947400709554314) (lf 9297969755648862617644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 1130504672680280102) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192107185) (lf 9003056044246666379320) (lf 132507192107185) (lf 132507192107185)) (lf 918823944650850332))) (node (node (node (lf 1006706695) (lf 1080973874818842696) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 864790090139303988) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 9002641686692668473352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345000124)) (node (node (lf 106505) (lf 7527091322972686172188) (lf 106505) (lf 106505)) (node (lf 1564843) (lf 8855446067257749012544) (lf 1564843) (lf 1564843)) (node (lf 7852564549) (lf 1044912086343876620) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 120958896808076) (lf 12214517814) (lf 120958896808076) (lf 120958896808076)) (node (lf 1728707) (lf 1130522263121756172) (lf 1728707) (lf 1728707)) (node (lf 110016382146554406048989228) (lf 9076590809066900946982) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195235)) (node (node (lf 130304812916909) (lf 918828887621337132) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162629) (lf 1130531061630828592) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880275) (lf 1062957271447371844) (lf 16577880275) (lf 16577880275)) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 1080987068958376032) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 1008905279020630068) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 8560172030501967134728) (lf 8389369933) (lf 8389369933)) (lf 141304359002353)) (node (node (lf 14161207443) (lf 8855355975473992138780) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 1080976068271833164) (lf 12953559221) (lf 12953559221)) (node (lf 7986815079) (lf 738668409583337486) (lf 7986815079) (lf 7986815079)) (lf 3424567)) (node (node (lf 1368227) (lf 131954818023496) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1130537656418992142) (lf 1630279) (lf 1630279)) (node (lf 9298226494919463764140) (lf 9002893910262034235440) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3482023)) (node (node (lf 91277957943850287122169870) (lf 6715425586424339398702) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097415308) (lf 1130512371275055172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 134706416615604) (lf 140750776565830) (lf 134706416615604) (lf 134706416615604)) (lf 17047249022)))) (node (node (node (node (lf 1597575) (lf 918833290969448500) (lf 1597575) (lf 1597575)) (node (lf 62126769446959) (lf 8855301942174068244526) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 138005084799056) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 140753998102608) (lf 7986913369) (lf 7986913369))) (node (node (lf 95118293049483) (lf 6715389547731715719196) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925142) (lf 918834385179476022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181712604) (lf 1153056753664835592) (lf 17181712604) (lf 17181712604)) (lf 3449251)) (node (node (lf 1237139) (lf 100067101294636) (lf 1237139) (lf 1237139)) (node (lf 17114341567) (lf 137997836312584) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 6789194535126662774806) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 88859811120685952352403462) (lf 139654889193596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 1130504672546062372) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856946225) (lf 1153055656837546032) (lf 62129856946225) (lf 62129856946225)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 107215269314624) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 8855446057362144362542) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 1130538762238869612) (lf 6510288983) (lf 6510288983)) (node (lf 2089211) (lf 9076897093423981297774) (lf 2089211) (lf 2089211))) (node (node (lf 11745222791) (lf 8855220867485170778140) (lf 11745222791) (lf 11745222791)) (node (lf 499763) (lf 918839882871832640) (lf 499763) (lf 499763)) (node (lf 1925283) (lf 8560117989505461846028) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 118759605059732) (lf 138550143057966) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197695665) (lf 1130537656016338952) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943787) (lf 1044925280483409956) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 59926672416781) (lf 819749695953223724) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 1130522264866586662) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419347177) (lf 9076861034940148318264) (lf 141303419347177) (lf 141303419347177)) (lf 1008895937198424092))) (node (node (node (lf 2617368583) (lf 112163272949836) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573477) (lf 9298023803242437673012) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 738665111048454152) (lf 1728715) (lf 1728715)) (lf 69826975227967)) (node (node (lf 663565) (lf 9297978754052024352796) (lf 663565) (lf 663565)) (node (lf 2056363) (lf 9372081002112122585152) (lf 2056363) (lf 2056363)) (node (lf 16443580645) (lf 1107962482066587660) (lf 16443580645) (lf 16443580645)) (lf 3375405)) (node (node (lf 1228942) (lf 109964048269376) (lf 1228942) (lf 1228942)) (node (lf 97926090784102505085681668) (lf 1130537656284774412) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139104127639725) (lf 9076897053841562697766) (lf 139104127639725) (lf 139104127639725)) (lf 3211625)) (node (node (lf 6936768500368374268044) (lf 9298077842039919706156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1130538758212337712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007157) (lf 8560262135479863541828) (lf 2007157) (lf 2007157)) (lf 13423370312))) (node (node (node (lf 1188989884648439812) (lf 1135039058432458864) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633258023) (lf 1080962874132316212) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980386013) (lf 7969885227341442498568) (lf 16980386013) (lf 16980386013)) (lf 141304358904001)) (node (node (lf 46732801122309) (lf 1008892084881096732) (lf 46732801122309) (lf 46732801122309)) (node (lf 12685058221) (lf 1080976068271849548) (lf 12685058221) (lf 12685058221)) (node (lf 7449927751) (lf 9076770939857856561166) (lf 7449927751) (lf 7449927751)) (lf 3178809)) (node (node (lf 10773348923200854310916) (lf 13690912844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503794375) (lf 1130504671472320532) (lf 15503794375) (lf 15503794375)) (node (lf 69826572574767) (lf 8707755012281399296048) (lf 69826572574767) (lf 69826572574767)) (lf 3449251)) (node (node (lf 97318524477583) (lf 8264952088618760306734) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 1130533261996294212) (lf 16040648847) (lf 16040648847)) (node (lf 8523800691) (lf 1153049061244076102) (lf 8523800691) (lf 8523800691)) (lf 918828892922937388))))) (node (node (node (node (node (lf 155655) (lf 810743601377476654) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 7527091332868290822190) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855441318030) (lf 138001997496390) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986667575) (lf 1062968266563715152) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 98966515908636) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730988573316399126) (lf 9372026952319524274228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1135030266232406172) (lf 1044909887320621064) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 141303419248833)) (node (node (lf 10537312403) (lf 1080949679992782876) (lf 10537312403) (lf 10537312403)) (node (lf 16980091037) (lf 9372026965513663807564) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 747678907372978196) (lf 16040927463) (lf 16040927463)) (lf 3522875)) (node (node (lf 810742502000967812) (lf 15033172052) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 1130533258775068692) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 1062946276331094064) (lf 16175194343) (lf 16175194343)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 864791194952532022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 8265060175009817395246) (lf 7583834161) (lf 7583834161)) (node (lf 65426915254343) (lf 1130534362850115672) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 9076897081329353392216) (lf 7852597337) (lf 7852597337))) (node (node (lf 112711552966797) (lf 8264916049926136627228) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737953558581) (lf 9371864823832450269238) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 7969732107153134878732) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 12416376981) (lf 123156845821996) (lf 12416376981) (lf 12416376981)) (node (lf 17114325167) (lf 1130493675550572552) (lf 17114325167) (lf 17114325167)) (node (lf 132506789388489) (lf 8560172038198548529174) (lf 132506789388489) (lf 132506789388489)) (lf 3293511)) (node (node (lf 1400875) (lf 8855220876281263800364) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 1130531060825522212) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722695729) (lf 972878680488017976) (lf 62129722695729) (lf 62129722695729)) (lf 878296495806578716))) (node (node (node (lf 11074117765) (lf 1135014321366990912) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 9372080992216517935150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272265) (lf 1130538762775740532) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675347516)) (node (node (lf 3288457229) (lf 810733700471226396) (lf 3288457229) (lf 3288457229)) (node (lf 417835) (lf 105558888316992) (lf 417835) (lf 417835)) (node (lf 7315726437) (lf 7969876222341210996748) (lf 7315726437) (lf 7315726437)) (lf 3211553)) (node (node (lf 1946329101) (lf 112162266251316) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620231119024) (lf 1130493675819008012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129722712141) (lf 140748494864420) (lf 62129722712141) (lf 62129722712141)) (lf 3375457)) (node (node (lf 97318390292621) (lf 864785692227010604) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044953874296258696) (lf 1130538757541249062) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1085498367919587504) (lf 7969885260326791331908) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1135014318951071772))) (node (node (node (lf 9597689991) (lf 10939449428) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 918833285667848244) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 9076590792574226530312) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 663601) (lf 8855301932278463594524) (lf 663601) (lf 663601)) (node (lf 8389140541) (lf 1135017065582329928) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 9003056020057410568204) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 794653) (lf 131954281152576) (lf 794653) (lf 794653)) (node (lf 112713432342661) (lf 1130511268139532302) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104396091565) (lf 9002839867066505691184) (lf 139104396091565) (lf 139104396091565)) (lf 3162479)) (node (node (lf 8707709976289488437388) (lf 1008900880974135340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1130522266074546232) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 9076861041537218084932) (lf 7852433461) (lf 7852433461)) (lf 15033720928)))) (node (node (node (node (lf 1138821) (lf 878307492130979886) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651750) (lf 9297978763947629002798) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 1130537660177088582) (lf 7583965261) (lf 7583965261)) (node (lf 139654554599654) (lf 1099005860212703312) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 1155085) (lf 10469670940) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 864791189785149494) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 8560262102494514708488) (lf 1843297) (lf 1843297)) (lf 9482770506746634698944)) (node (node (lf 12147925125) (lf 9298167905236374257692) (lf 12147925125) (lf 12147925125)) (node (lf 8523358271) (lf 1135030259721961556) (lf 8523358271) (lf 8523358271)) (node (lf 16577847527) (lf 1044916484390387732) (lf 16577847527) (lf 16577847527)) (lf 3440961)) (node (node (lf 8412526040113556504708) (lf 16107044950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1130500273559961622) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718443) (lf 8707836077074692112432) (lf 17114718443) (lf 17114718443)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 900825489529700416) (lf 2483101701) (lf 2483101701)) (node (lf 132504104607917) (lf 1008901980485746734) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 1130533264412213352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338862825560) (lf 9076897090125446414440) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 918828892453707914) (lf 6641611578635998052380) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1405158271937331252) (lf 8855446061760190873654) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1876131) (lf 792710505600253964) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 14564139159) (lf 105564793733166) (lf 14564139159) (lf 14564139159)) (node (lf 4362543153) (lf 1130511267736879112) (lf 4362543153) (lf 4362543153)) (node (lf 128108541542600) (lf 792723699739787300) (lf 128108541542600) (lf 128108541542600)) (lf 3490125)) (node (node (lf 15772000427) (lf 810742496698466348) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1130538757407031332) (lf 128106595147973) (lf 128106595147973)) (node (lf 13577312605488242360368) (lf 8560262128882793775160) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 864780749122306076))) (node (node (node (lf 13221798021) (lf 918844288233209928) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 9297978767246163886132) (lf 31339638464533) (lf 31339638464533)) (node (lf 778267) (lf 7305541231908302716936) (lf 778267) (lf 778267)) (lf 141304224719085)) (node (node (lf 401423) (lf 9297969746852769595420) (lf 401423) (lf 401423)) (node (lf 1548459) (lf 1008911876090413120) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 9002902897670079692812) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 103364630315148) (lf 105565330604086) (lf 103364630315148) (lf 103364630315148)) (node (lf 1614019) (lf 1130511268005314572) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 6789194543922755797030) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)) (node (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 1130512369932877872) (lf 1663115) (lf 1663115)) (node (lf 16577896691) (lf 1153030369411907652) (lf 16577896691) (lf 16577896691)) (lf 13087637548))) (node (node (node (lf 10134610055) (lf 131952334995542) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820749) (lf 7305793433487435923464) (lf 6241820749) (lf 6241820749)) (lf 1153061709118619838)) (node (node (lf 12013707411) (lf 918820091528314908) (lf 12013707411) (lf 12013707411)) (node (lf 4094009373) (lf 9372081006510169096264) (lf 4094009373) (lf 4094009373)) (node (lf 9003074085041038983332) (lf 9076897039547911536652) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869)) (node (node (lf 303139) (lf 13422461000) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1130531059349127182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9298240007368016167084) (lf 7969876242132420296752) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375473)) (node (node (lf 61026049810471) (lf 9298167914032467279916) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 1130537659237564472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 138554908754148) (lf 1044943972181082182) (lf 138554908754148) (lf 138554908754148)) (lf 16912769148)))) (node (node (node (node (lf 1138823) (lf 819754099167117364) (lf 1138823) (lf 1138823)) (node (lf 3288719405) (lf 864786791604420654) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 138004279394384) (lf 5839167571) (lf 5839167571)) (node (lf 139654554501302) (lf 1108015258624950352) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 5167620109) (lf 139648446742556) (lf 5167620109) (lf 5167620109)) (node (lf 135801968320663) (lf 900819986804178998) (lf 135801968320663) (lf 135801968320663)) (node (lf 141302345474265) (lf 9076861008551869251592) (lf 141302345474265) (lf 141302345474265)) (lf 3187075)) (node (node (lf 1252030384766599174) (lf 9372080982320913285148) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953575607) (lf 1144037459110920278) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 1153055654958497812) (lf 16577781927) (lf 16577781927)) (lf 3195205)) (node (node (lf 10847144912193109418018) (lf 138553498501216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 140754333909014) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 1153051258790969392) (lf 1974385) (lf 1974385)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 105564055699520) (lf 2483200005) (lf 2483200005)) (node (lf 131954281685166) (lf 1008901980485763118) (lf 131954281685166) (lf 131954281685166)) (node (lf 53332287348821) (lf 140754334580840) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 1153052362329145452) (lf 1024123) (lf 1024123))) (node (node (lf 11745222795) (lf 783712102706954268) (lf 11745222795) (lf 11745222795)) (node (lf 12953526453) (lf 9372080996614564446262) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 9076590794773249785868) (lf 1892515) (lf 1892515)) (lf 3162391)) (node (node (lf 14564139145) (lf 11677646894) (lf 14564139145) (lf 14564139145)) (node (lf 106115557171377) (lf 1130531058946473992) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449960491) (lf 882795692287361060) (lf 7449960491) (lf 7449960491)) (lf 3539285)) (node (node (lf 1417261) (lf 7084369473998944649260) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1130511269750145062) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419363561) (lf 9076843020541638803512) (lf 141303419363561) (lf 141303419363561)) (lf 918841536836894748))) (node (node (node (lf 1543577607) (lf 1135017070347386952) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337364) (lf 864790090273521716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 9076428662987640897544) (lf 1810643) (lf 1810643)) (lf 9445872513899808129212)) (node (node (lf 3288440841) (lf 819740899725983772) (lf 3288440841) (lf 3288440841)) (node (lf 2056383) (lf 9298167925027583557696) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 1062926485121794060) (lf 7852564517) (lf 7852564517)) (lf 3260711)) (node (node (lf 990895282651824268) (lf 123157516910646) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1613893) (lf 1130531059214909452) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 891803991053746214) (lf 139104396091627) (lf 139104396091627)) (lf 3309923)) (node (node (lf 130304007577741) (lf 918828887755554860) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1130533260654116912) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 1098986069003206724) (lf 16577880243) (lf 16577880243)) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 1135030262339436640) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 1080962874132299828) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241755165) (lf 9076680864566774104072) (lf 6241755165) (lf 6241755165)) (lf 141304359002337)) (node (node (lf 945853788350218387) (lf 9298077833243826683932) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559213) (lf 1135019264605585484) (lf 12953559213) (lf 12953559213)) (node (lf 7047274567) (lf 7969786151448175050766) (lf 7047274567) (lf 7047274567)) (lf 3473719)) (node (node (lf 1400995) (lf 138551887888456) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 1130493676355878932) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9298240007367613317292) (lf 9076680886557006659632) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619)) (node (node (lf 97318524510375) (lf 7084360467899201519662) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040681671) (lf 138001863278660) (lf 16040681671) (lf 16040681671)) (node (lf 1135041812513980596) (lf 8560262136579375169606) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 810742501865848876)))) (node (node (node (node (lf 1204363) (lf 98966985932852) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 9298023799943902789678) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610133) (lf 138005219033168) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913337) (lf 9003056061838852423768) (lf 7986913337) (lf 7986913337))) (node (node (lf 112710479093899) (lf 7084324429206577840156) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076626847213796245654) (lf 918834385313693750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17181712600) (lf 6493920523659648335884) (lf 17181712600) (lf 17181712600)) (lf 3482023)) (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (node (lf 12819292335) (lf 1130480481410842632) (lf 12819292335) (lf 12819292335)) (node (lf 7047258185) (lf 7231916392896497319958) (lf 7047258185) (lf 7047258185)) (lf 3342661)) (node (node (lf 819750800901554310) (lf 6641611587432091074604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745221) (lf 1130511269615927332) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913489) (lf 1153056756349190192) (lf 62129856913489) (lf 62129856913489)) (lf 1597475))) (node (node (node (lf 10000343173) (lf 1008911880586788928) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 9298167915131978907694) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 140754334613612) (lf 5973401673) (lf 5973401673)) (node (lf 2056435) (lf 1153056760509939822) (lf 2056435) (lf 2056435))) (node (node (lf 1171591) (lf 9297942725255005323292) (lf 1171591) (lf 1171591)) (node (lf 499755) (lf 8265060184905422045248) (lf 499755) (lf 499755)) (node (lf 1990851) (lf 9002839847275296391180) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 118759605059720) (lf 139649654702126) (lf 118759605059720) (lf 118759605059720)) (node (lf 869299194305118384) (lf 1107960283042897928) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772246187) (lf 1062939679261327396) (lf 15772246187) (lf 15772246187)) (lf 3490135)) (node (node (lf 59926403915789) (lf 8264961094718503436332) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 1130531060959739942) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057856689) (lf 9076897063737167347768) (lf 132507057856689) (lf 132507057856689)) (lf 1008913529384468508))) (node (node (node (lf 4764852231) (lf 1008918477656555596) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573461) (lf 9371810779537410097204) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056403) (lf 792708306576998408) (lf 2056403) (lf 2056403)) (lf 14093884496544902529118)) (node (node (lf 5436219405) (lf 9371765730346996776988) (lf 5436219405) (lf 5436219405)) (node (lf 1126004373065187498) (lf 918844280784126024) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15638241477) (lf 8560262104693537964044) (lf 15638241477) (lf 15638241477)) (lf 3391789)) (node (node (lf 1556630) (lf 112163071557696) (lf 1556630) (lf 1556630)) (node (lf 97926681079912863791333380) (lf 1107962482402443276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104396091621) (lf 1153055656166457382) (lf 139104396091621) (lf 139104396091621)) (lf 3309929)) (node (node (lf 8707709976289488486564) (lf 9371864818334892130348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 140754334122032) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389566579) (lf 8707836088069808390212) (lf 8389566579) (lf 8389566579)) (lf 13690830883))) (node (node (node (lf 13490004101) (lf 1144046257687216240) (lf 13490004101) (lf 13490004101)) (node (lf 65425170161703) (lf 8855446060660679245876) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101304989) (lf 8560181037701221892104) (lf 15101304989) (lf 15101304989)) (lf 141304358772929)) (node (node (lf 10182836931262867980292) (lf 1080949679992766492) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685058205) (lf 1144026463994560588) (lf 12685058205) (lf 12685058205)) (node (lf 7449927719) (lf 9076861011850404134926) (lf 7449927719) (lf 7449927719)) (lf 3277113)) (node (node (lf 10773348927598900822020) (lf 123158993305676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503777927) (lf 1130512368053829652) (lf 15503777927) (lf 15503777927)) (node (lf 69826438324271) (lf 9002902917461288992816) (lf 69826438324271) (lf 69826438324271)) (lf 3506553)) (node (node (lf 131403519221927) (lf 8855247898978539700270) (lf 131403519221927) (lf 131403519221927)) (node (lf 15973564614) (lf 1130534361507938372) (lf 15973564614) (lf 15973564614)) (node (lf 7986896983) (lf 9076861042636729712710) (lf 7986896983) (lf 7986896983)) (lf 1008900885470511148))))) (node (node (node (node (node (lf 548871) (lf 819750800632234030) (lf 548871) (lf 548871)) (node (lf 131403384971407) (lf 819750795330633774) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 1130531063107223622) (lf 5436448841) (lf 5436448841)) (node (lf 69826975260727) (lf 1098997064119550032) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11476787339) (lf 105563585773596) (lf 11476787339) (lf 11476787339)) (node (lf 101717107957927) (lf 9372080995515052818484) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510338135) (lf 1098953083654373384) (lf 6510338135) (lf 6510338135)) (lf 1157564759124345056)) (node (node (lf 12147925139) (lf 1134992876326535196) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 9372081008709192351820) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 7305703368091958116372) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 1026919682631049378) (lf 16107044948) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 1130537656821645332) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114734831) (lf 1098975073886928944) (lf 17114734831) (lf 17114734831)) (lf 3416479))) (node (node (node (lf 1089541) (lf 900827140072210486) (lf 1089541) (lf 1089541)) (node (lf 106114751783085) (lf 8855355985369596788782) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1130537661385048152) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 1153055659521900632) (lf 7852597305) (lf 7852597305))) (node (node (lf 774704907278172292) (lf 8855211860285916020764) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3825655861) (lf 1008906378532257846) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 747674509326467084) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 14563860629) (lf 131952938975276) (lf 14563860629) (lf 14563860629)) (node (lf 2089151) (lf 1130494775062216712) (lf 2089151) (lf 2089151)) (node (lf 1080992019110461640) (lf 1107967979624726550) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663)) (node (node (lf 3154485291) (lf 7084360466799689891884) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 1130533259848810532) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722499121) (lf 1044936275599687736) (lf 62129722499121) (lf 62129722499121)) (lf 783715955829489692))) (node (node (node (lf 13221601413) (lf 1144019869408149568) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 15034163400) (lf 140754334679156) (lf 15034163400) (lf 15034163400)) (lf 14020088513050675216444)) (node (node (lf 122889) (lf 810733700605444124) (lf 122889) (lf 122889)) (node (lf 94905178124558540946620442) (lf 1008911876090396736) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852597349) (lf 9002893890470824935436) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 85837127663780156267462668) (lf 12080283700) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620096901296) (lf 1130494775330652172) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 68726792478797) (lf 8707836070477622345764) (lf 68726792478797) (lf 68726792478797)) (lf 3408225)) (node (node (lf 130304007577771) (lf 8265006130714777223212) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044953874296242312) (lf 140754334040102) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1990771) (lf 8560181070686570725444) (lf 1990771) (lf 1990771)) (lf 1144003926019784732))) (node (node (node (lf 10134560903) (lf 13086933076) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 918833285802065972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321741) (lf 1153018270757289992) (lf 6510321741) (lf 6510321741)) (lf 141304358953199)) (node (node (lf 1204243) (lf 9298023790048298139676) (lf 1204243) (lf 1204243)) (node (lf 4094074925) (lf 1008916274136924232) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 9076842996352382992396) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 6510092317) (lf 138551351017536) (lf 6510092317) (lf 6510092317)) (node (lf 125907571875973) (lf 1130512367651176462) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507057627309) (lf 9076626843361478115376) (lf 132507057627309) (lf 132507057627309)) (lf 3285391)) (node (node (lf 1433647) (lf 1080958476085805100) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1130531062167699512) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 9076897070334237114436) (lf 68727329169461) (lf 68727329169461)) (lf 15033983072)))) (node (node (node (node (lf 1204357) (lf 1008901984982138926) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651726) (lf 9371765740242601426990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 1130538759688732742) (lf 6510223433) (lf 6510223433)) (node (lf 1144050111280365750) (lf 1108013059601662032) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3020005387) (lf 10469687324) (lf 3020005387) (lf 3020005387)) (node (lf 135801968418983) (lf 8265006136212335362102) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510338129) (lf 1153040260990173192) (lf 6510338129) (lf 6510338129)) (lf 1157564758318907584)) (node (node (lf 99516339626117) (lf 9371954881531346681884) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309039) (lf 1144037459110920276) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 9076843000750429503508) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 1368103) (lf 16912449622) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1130531059885998102) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 9076770958549554233392) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 900827140743299136) (lf 4630585349) (lf 4630585349)) (node (lf 105564995961004) (lf 1080959575597416494) (lf 105564995961004) (lf 105564995961004)) (node (lf 103366625961301253300994070) (lf 1130534363923857512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862825528) (lf 1153055660595642472) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 7527046286980775231620) (lf 6715398554930970476572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106115288719541) (lf 9298167919530025418806) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925351) (lf 7969786150348663422988) (lf 1925351) (lf 1925351)) (lf 3195157)) (node (node (lf 12416360585) (lf 109962840309806) (lf 12416360585) (lf 12416360585)) (node (lf 11806208975238779568176) (lf 1130512367248523272) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131957033582792) (lf 7969786163542802956324) (lf 131957033582792) (lf 131957033582792)) (lf 3375445)) (node (node (lf 11745452171) (lf 8264952087519248678956) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 140754334023716) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192107241) (lf 9002983986652628320312) (lf 132507192107241) (lf 132507192107241)) (lf 878307490923020316))) (node (node (node (lf 7231862348606289805445) (lf 109964249694280) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864357) (lf 9371765743541136310324) (lf 64325255864357) (lf 64325255864357)) (node (lf 679963) (lf 630578719991365640) (lf 679963) (lf 679963)) (lf 141304224719069)) (node (node (lf 663567) (lf 9371756723147742019612) (lf 663567) (lf 663567)) (node (lf 2056381) (lf 1080969471202082880) (lf 2056381) (lf 2056381)) (node (lf 7315693637) (lf 1153030365653811212) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 120956816359564) (lf 109963377180726) (lf 120956816359564) (lf 120956816359564)) (node (lf 1630403) (lf 1130512367516958732) (lf 1630403) (lf 1630403)) (node (lf 62129722466349) (lf 8707655927592038826022) (lf 62129722466349) (lf 62129722466349)) (lf 3514795)) (node (node (lf 130304007577765) (lf 900814489111822380) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 138000521101360) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 972885277557784644) (lf 16443662547) (lf 16443662547)) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 138549404860502) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 9371864822732938641460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 882780299124572168) (lf 8389369941) (lf 8389369941)) (lf 1153061709118554302)) (node (node (lf 14161191059) (lf 918820091662532636) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 112155958083660) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 1153055654421626892) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 319523) (lf 13422477384) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 1130533258372415502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855504637150434525356) (lf 8560172052492199690288) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408241)) (node (node (lf 61026049777679) (lf 9372026947921477763116) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 1130538758749208632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135041812513980596) (lf 1098987168514834502) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 864790095440904244) (lf 1204359) (lf 1204359)) (node (lf 62125695688749) (lf 864786791738638382) (lf 62125695688749) (lf 62125695688749)) (node (lf 133055068520594) (lf 138004547862608) (lf 133055068520594) (lf 133055068520594)) (node (lf 1144050111280365750) (lf 1108019656671526992) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 5167751181) (lf 6420241642551826022428) (lf 5167751181) (lf 5167751181)) (node (lf 7010591510958326464662) (lf 9298059833138968330294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101296856) (lf 9076897037348888281096) (lf 15101296856) (lf 15101296856)) (lf 3318163)) (node (node (lf 1252047976952643590) (lf 95669054717996) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12953575599) (lf 9298240000213807661152) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 738672807629848598) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 10847144907794593103878) (lf 139653010145376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 1130494776941264932) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856946281) (lf 1153052358302613552) (lf 62129856946281) (lf 62129856946281)) (lf 3473791))) (node (node (node (lf 4630683653) (lf 107215269298240) (lf 4630683653) (lf 4630683653)) (node (lf 131954281685164) (lf 1080959575597432878) (lf 131954281685164) (lf 131954281685164)) (node (lf 5973401685) (lf 1130534364192292972) (lf 5973401685) (lf 5973401685)) (node (lf 1040507) (lf 1153055660864077932) (lf 1040507) (lf 1040507))) (node (node (lf 1171595) (lf 783712102841171996) (lf 1171595) (lf 1171595)) (node (lf 105565532897460) (lf 900825484362317888) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990891) (lf 1153018271025725452) (lf 1990891) (lf 1990891)) (lf 3277079)) (node (node (lf 101165137297544) (lf 123156980039726) (lf 101165137297544) (lf 101165137297544)) (node (lf 141300197728441) (lf 1130533257969762312) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 891802891542118436) (lf 16040960235) (lf 16040960235)) (lf 3359063)) (node (node (lf 26941055082509) (lf 7527091331768779194412) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906181) (lf 1130512369261789222) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507192074417) (lf 1153049060304551992) (lf 132507192074417) (lf 132507192074417)) (lf 107212853379100))) (node (node (node (lf 2617319431) (lf 112155823800355) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740197) (lf 8265006135112823734324) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 7969633025762309292040) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700)) (node (node (lf 5435924489) (lf 819740899860201500) (lf 5435924489) (lf 5435924489)) (node (lf 1466539) (lf 9371954901322555981888) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 1071933684510752780) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 12819030159) (lf 131953610063926) (lf 12819030159) (lf 12819030159)) (node (lf 46734412161093) (lf 1130533258238197772) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057873101) (lf 1107976775717748774) (lf 132507057873101) (lf 132507057873101)) (lf 3342691)) (node (node (lf 130303739076749) (lf 8265060173910305767468) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130534360165761072) (lf 59928820162573) (lf 59928820162573)) (node (lf 16309182643) (lf 1107993268392165444) (lf 16309182643) (lf 16309182643)) (lf 13422362659))) (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 1144013269855010868) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 1153029265873731592) (lf 8389369885) (lf 8389369885)) (lf 141304359002305)) (node (node (lf 1220629) (lf 9371864809538799108124) (lf 1220629) (lf 1220629)) (node (lf 12953559197) (lf 1144026463994544204) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 9076590795872761413646) (lf 7047274535) (lf 7047274535)) (lf 3506487)) (node (node (lf 1466531) (lf 139651399532616) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 1130494775867523092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 891809488611885104) (lf 1957999) (lf 1957999)) (lf 3375481)) (node (node (lf 97318524510351) (lf 810743596075876398) (lf 97318524510351) (lf 97318524510351)) (node (lf 13624729743) (lf 1130522266879852612) (lf 13624729743) (lf 13624729743)) (node (lf 138554908639412) (lf 9003056051943247773766) (lf 138554908639412) (lf 138554908639412)) (lf 864785697394393132)))) (node (node (node (node (lf 1335435) (lf 1008905283517022260) (lf 1335435) (lf 1335435)) (node (lf 4362477613) (lf 9371810776238875213870) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 17181925456) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815065) (lf 9076843038133824847960) (lf 7986815065) (lf 7986815065))) (node (node (lf 95118293049477) (lf 7527046286976412385308) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651826838) (lf 8265060179407863906358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 9002677717688710758412) (lf 843877) (lf 843877)) (lf 3514795)) (node (node (lf 1499287) (lf 109962706092076) (lf 1499287) (lf 1499287)) (node (lf 1564855) (lf 1130481580922486792) (lf 1564855) (lf 1564855)) (node (lf 7584161865) (lf 7969786155846221561878) (lf 7584161865) (lf 7584161865)) (lf 3162439)) (node (node (lf 1035923583015338118) (lf 7084333445201925619756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 1130512369127571492) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 9002893914660080746552) (lf 62129856913457) (lf 62129856913457)) (lf 10940022812))) (node (node (node (lf 11074084997) (lf 1008913531800387648) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 9371954891426951331886) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 1130537662861443182) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 1153056760912593012) (lf 2056427) (lf 2056427))) (node (node (lf 1433743) (lf 9371729701549977747484) (lf 1433743) (lf 1433743)) (node (lf 499739) (lf 8855355995265201438784) (lf 499739) (lf 499739)) (node (lf 1990819) (lf 9076626823570268815372) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 118759605043336) (lf 100067638165556) (lf 118759605043336) (lf 118759605043336)) (node (lf 9445602264933595545776) (lf 1130538755527983112) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9224444023324234301610) (lf 1071946878650286116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539287)) (node (node (lf 90671650296583557193433100) (lf 9297978762848117375020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296258756) (lf 1130533259983028262) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 141303419347121) (lf 1153055657374416952) (lf 141303419347121) (lf 141303419347121)) (lf 1080953531236483100))) (node (node (node (lf 2617434119) (lf 1008918479804039244) (lf 2617434119) (lf 2617434119)) (node (lf 101716973625493) (lf 900818887158333492) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 7969786148149640167432) (lf 2056395) (lf 2056395)) (lf 14093884496544902529086)) (node (node (lf 401417) (lf 7527136358968959959068) (lf 401417) (lf 401417)) (node (lf 1548349) (lf 8855355999663247949896) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 8707836057283482812428) (lf 15638241445) (lf 15638241445)) (lf 3440941)) (node (node (lf 1556622) (lf 12885590080) (lf 1556622) (lf 1556622)) (node (lf 97926681115941660810297348) (lf 1130538755796418572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057823949) (lf 7231952435987167510576) (lf 132507057823949) (lf 132507057823949)) (lf 3342697)) (node (node (lf 8707655931444491223180) (lf 94563772039212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 1130511270958104632) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329415253) (lf 1153040265016705092) (lf 68727329415253) (lf 68727329415253)) (lf 13691805772))) (node (node (node (lf 109960357789828) (lf 1144052854756982908) (lf 109960357789828) (lf 109960357789828)) (node (lf 65424633159703) (lf 9298167918430513791028) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353229) (lf 9076689871766028861448) (lf 16980353229) (lf 16980353229)) (lf 141304224686305)) (node (node (lf 10182981046450943836164) (lf 1134992876326518812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091061) (lf 8855446073854818779212) (lf 16980091061) (lf 16980091061)) (node (lf 7986798663) (lf 1153056754067488782) (lf 7986798663) (lf 7986798663)) (lf 3359035)) (node (node (lf 99517413499013) (lf 131955086458956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 137998642053140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 110621361578709332567834670) (lf 9076689893756261417008) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3187075)) (node (node (lf 105015240155279) (lf 9297969756748374245422) (lf 105015240155279) (lf 105015240155279)) (node (lf 13557612686) (lf 1130537660042870852) (lf 13557612686) (lf 13557612686)) (node (lf 7986896951) (lf 9076897071433748742214) (lf 7986896951) (lf 7986896951)) (lf 1008913530458210348))))))
set_option maxRecDepth 524288 in
private def p25433 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15b47b1c4b70bd93d861a484d308320d7a7afc7070e4e3c5a77cc34f075e3be27aec41b06bd09c67aa827102313d6e2738efa9eb30d3472b4f5784fe3d2a014c02d0052328a08bc34b06ee045c138c2710e453d5627f842b06ed3d4e3ae807b1ea31d0c354429f8a2601ac1bf429d853a0b4414f4f4f80763cd27a6c4db0a5900d60b680349e9705bc7a34f499e1a01ea7a3c4f700be066236ac6d504e31d9c35b426d84e20b2c1364ea580ee3a92335c5870cd5164619285908bef17c452d82ef134d17c617282e105c626ca2bac3c907fd15c62fb84a90be1129e2ba84a70ae13d1633f849a9e8718d423980971dae15440e08f418f161b863b986e09e7f178c2f28ac89e7b1d643bf871f1e313cee0d381f29e7302040534f378b9a139c2f74cdd8592057a65ec0b7004932e666e8cb9197a32ea672c4a519c3129c2c94cdd99ca33843138cdc99cb18ac3148ce4997b189465e4d5589ea13dc6aa417b82da00c40de817a9e6b02040554f338c7618e434546158b9a17ca308c61109621852777c2c71dde1e0a73ace7508c1068e28a81a29e6311e424b4f2f892e3cb622b83fc9e5711f424b47058f360b1c38887049e530a0c3ca86f38ef61bca793c50d0cce183a792c34d09ce0dc20d5c1dd03ca06ac0544ead86463ab2791c08101513c860ba81ab00490cc633483310d1d3c7e13b81989e3b0c5c19e4f1b8e3e3c5a78cc5031e2f0d2c1ba4e25869a0da2100c2010cd2164a6d8ce250c4e18946d84e259b7a18ac7124f15840608d266dc0e119b53c4e1a5806306ed3c4607080d319a536b630e861b1b593c3e0b9851109811a5e36b86970e4a0de2786ce550d4903ce07984168d2b1a9434a871f06e93c2e29081970f1f39543ac472f8f1e1e443974f0997b218645ed4f079836186460e4f05874e0e345974f038352082a780cbed049a2e1a77fc5e1170d3bf62f089468e671dec3994efb869a0ee477cc04106dd3bde260863d0ba611820ecc4e10b6219342b581d907c60f7476c43e18a0a14a20ecc4e10b6219342b681d90c7619a41f081d3038e0b7477ac5d10bd93bbe3c886fe87c313842d8864d0ad60f840ec866907923bba779c30b065d1de63c486310d371a6c3bc4ef188d2190a777c3ed08f21a4474085f69ddb0d241ae4eeb8d8e3ba63bf871e9dcf09dc4a74ee582da05ea656ccb501b63622322c6350c890fa606980e101be32b21f0c4e10b6219342b583e107d23b62321c6350c853b6e31a82eb0c8907660ec85b109c219342b5864d0b621a1c24a8eb909c20f8476cc5ed0b9f18f476c41d98b621384326856b03b21a1c23c8eda83b319a431d85b109c219342b6856b1dca07541f083e90396076424b846105ba1a442e7833d04b217ba772c6690c7613842d8864d0ad615b477085d11d6e11e434885f705ea0b740e38e809dc70d24264839906b93b863268edf89c217b276ec1c705b93b6e24b86869db3173c2304035849a132c01a817c81630c9c33740ad815a00340584e59863e396276bc2ef0aa2192232ac63b063619f4336850d05f211ec32a85371d9d3936239854b1c993b5631d867d1da70c6c3374ed188fe1952767c6390ca619542e684e109810d1e0b8803f09d209840c54345868e0b241a24ecd80960daa765ce4b0e893a0e1138e829d9313741b44ec7899605ea762c17305120682761c6cd01fa1ace34b86b29d8305cc285819e9d7f144c6d3c5cd051a184a121c24305b9369675f8da51b4e187c6d54ebf9d7e380c3118e0e9d7f18ac3108e088ce318ec3384ebd869a05c402680248ecb1dfc3b24ebb89d601341b646cf8e861c6a364c7810d911a662e6861283f31a6436741f583f207d416e4eb988f23ade1e483ec9d6b18ec0d185110a2a19c2759c17303451afe23e86be9d6302fc1074eaf896e17ba756c0bf02bd164631d85910cdd3aae17b83428eeb0be41a147618e321ac63b386b08ddb1dd43b046a18d421bb2754c6390ca93a9e3c087149d4b145c0d04ea38ec21dd438b47378f221cda36ec7870db93a8639b87910f051cf63a7873c8e771a6c39d4e9f89020bdc0a94e9d8e361d0c36640a58902029274cc4831d313a6e38a87810eb53a6618281529d2f178c17586469d2b14dc2b64e899d1216aa749c6eb0ef61e22748c1a904193a3e3018e3a8a631294307452f8a5e12942984e8d8a1a183a745c5ad1d131e3c3c8876c8ee339942a6878b0b561a7634e87709ccb0bb47324e879c961e0a742c7930f0a39e2741c2f5067939e61748e789d030ad47234e7f8142054a73ec17502ee0b7273dc639060615a432b4e5b8c6a396a351c6a30dde0a0a73cc63508ee178c3234e5d8612397235dc7870d7539de730832e9ceb03cc0ae4e738e161ba63c386e89ce30d441a984609cdf08ec12a4e6d886e10542114e6b882a10c2734c0a302fe078a733c54d0381399623b854d0c91398e31a82ab0bc60cbc3228e618f0a1c2a72fc2fd0216054272ec23b0505396e23b86469cb3047c0ae4e5789ce0dba72ac77f0da1394e3cd832f0e1f1a8438747518d2a1d4425146e78ee61b9a728c1f30eda1b963c886e49c9f03ac0124e4d8b5619243b787858f0e1e12725c7910f1d392616582989c8f0bcc19e4e4589461d643bf8750814b029435fc30102a51a7e34f86be9c8712dc257815d023e184a720c3cb07f9) (q (ReplayFast.packedGroup 6 0xd760318f271f1d023e03f803d1a0603a401d8ca3008234d40138061069614bc2ca80d9018634b467985bd0b6e3b0469e8d3f1a560f64267853302de0d7438d87130e861dfc3b186930aa6023c0044fc382e63a927cec2751f393e4e6998509076a14b426d8d411f2618a469c4f939a8234cc7c98fc29ec3009c0208f611a6913fe03184fe9e4f3c9c36c4fd98006316c69b8d171fb234dc69c8d17084e018469d800318b60d2c69581730a16068409782730516340c6a180e904e103fe01980e90836051407f4fdb8632057a7ecc50300c63dca7ebc34d06dd3f562678d3d0c4635146a185bb1f9d3f4e6968fd18c52188c6a28d411a86170426d8fcf8a0e14a23b4c1730a161da40d04fcd8c3a35027e5c2f702993e667cc83769f57141c7d54f9d8a5e3ecc6998d2d065a253c7ce895a8ed30a547d544fb884e01841a586291a82351426d85290b2a16ec2da8d3d1a7e13ec299876906ed3f0e30e8d429f3b0c5414b82cb06793dfe7bf8d3e9e37142c30ac3bb1f3d064e3bf86b4800734ec00181930a123eec69a84cf1f3a34f224fc275033109661a680470c29045e12c81f705b9000e69b80590326127c7e18f1b00063e1408b8d389e37016403d8fcb0d5634ac38387271e3513fe27f8f751e3d3f2e02c8f529f7f0f242004f1f82de3c7a7cbc5330aa514062ea82dc894314a429784dd0781064e0c9805700a634ac6798ec11f850f967d9852e83273efc69b84a107ca350c7cb8d2b0a0205bc7ca8d3900f61aa43a186d7033209dc0c98d3289430d3c2504ec183f63b027dfc05907ca350c7cb8d2b1eaa345c0a480591f2e3d4c6954f55869609fc7aa8f999f1e3dd67ba87249f2f3f0c76081fb1e7b031c67943e58a0e0f9426c8fbf1f8518561f3836c87cb185469580571e7a34dc7c98d3907ca3e64699819300f50f961a785071f2d0f7e1f283df08c13e667c98d3900ae3e6403d4fa989ba3ea279ec6151a56015c2818fcb1a723cf403d8003022f052468b8427022d3f2e30a8d2b00ae3f267c28f539e7a01ea38fcf530e3d3f1e20f8d408c2b141c5d081731f8e34dc7c98d39033e06847dd828f052a34d468b802f00aa01ec35387810e2a18547b080df1a8234b426d85cd0bda0bfc0fa4f93869e141c7c94fc782e634f4283834b00b2067c0d08273052a345c7e3807b00063e1469c842702321adc3b387231e360ddc69684fb019234fc1048cf29f8f079c02c86ab0e0e1c9c3b58f1b1a5a032467982091a7e14cc2cd84fb0b013c6e78d8fc59a7e13ec78b4fc381be34b27e0c1f7038e021c0d94fbf8b7a14a27dec7810ea6128a7ddc509075a3e7a7dccfb31a591da639285810e861da27dbcd031f6b098c2f94fb38b8235127d8c7150f021c8478c4faf89b214a27cec4d91f393eb60b780571e3f140478f4fab8c46350a7d4c3ad0a4d3e9e14581a09f070d347c14fa58b7614a27d1cf630ad53e767ce85289f43173432685ec9f3b16ec6a241938d4e1e0438a81931f420eb469a8349005e0d7c20d8f9d1a06350c13f81251a2d3e862848fa11a86186c7a68d409f433e7469a8f9f89ba14b27cec3491f3d1286013802f1a6a0eb426e836e8327015c0b786a70d521e043a187150dae06640c984a10a0213f46a18d3f1f3a0eb469a8f9f805e0d7c7b0841b0c2a35041318d029f3b0fec67981e91a5a16dc2974f998d4e1e0438a86a90e861b5c02b86230c5235146a18d410b9a3e741398f989f3b05bc284819909fa34fc7cdc6670c193e66284834f06fe184c1d685cd1a6a35040178f608c2b00bc7b08d4109b618527cbc37f005e0eb469a4f958a120d3c7c9c3b106fd3e4619682ac9f07012c7c14f8f82de140c0cc4ec58a163b127c5cf8b1a553e363338d449f17142c7c4c17303413e1e2858173052a06827c2c027005e34d41a684dd1f070edc1b74f7f8b6a35127afc1e9032d3cf63558f278e0e1c9c78c44ff869613fc21283769e3707f47604d559e7a355478d8c5b00d634dc1c88f269e37031c1ca8cf300e234da6aacf3d00a23c6c62d806b00ce01a40328d371a2e34ac6aa8cf31efe3c9e69c8f5b1a82189c09a8d329e3734f402880c719e601bc038806d1a56355469b8d171e361dfc3ac85210b2a165c69f8d451ebe3c9a7c0c32702b93dfe0b7834b084e0ddc39287430dae1d740cb852103de16547bf4e578016006c72b4f7f9a7e3c9c6a24f538efe1a9403d4f3d9a7a014469a8f3d18b600bc1d080c719e601bc038806d1a56355469b8d171ea615120e8c1d1038a0b727bec6991a813cf669a805100d6019c0348d551a2e34ac79e8003006e340c7bc8f7b825e34ca7afcf5f0db13de60b78275022a1b540cc4f3d9a6a01ac69b80691a56019c68b8d551a7a014479e4f778c22184c2868ed49eeb1d0c36b4f73826a04bc69c8d03084e03a408b4f3d870e3cf42a2c16f070e0d2429085950b2e34fc6a28f270da61b643c087070ea61c54393835d1eaa15146a184a30a1a199c2e3860c9e4f05bc0cc8f57032e09cc6a181e70a1a199c7938f71896e164a7b7c1d501560f3c1f38d35005e0d727b6c00b002a131469e84c903aa34d41f380aa9ed73ba43ac41498056340c075802f1a6a0d3401480271742037c0638d2d19e60204012817702ea05240ab82dc829307440a48f389ed307ac0cb4f6782de13dc2514f658c9a) (ReplayFast.packedGroup 6 0xf9c7b68d54851f08146968c5b00060a3c02b805500a634ac68b8cf303f6068c38d428f811e000c35487430dae0a3c38d851300063df47ca8273052a34fc69584f1033305bc0cc428f811e0a3c68b449f82de13dc24f428f8d521d0c36b86ab0e0e1d7c1a780030c4e18846a08d431a8a144c2e68f7d1f2a09cc69f8f4b09e234ac03b837f075634d426485210b2e3b8469e41498a723f02047cd371f0e023c62d805900f600ac0998d02811f316c02c8f851a660a3c695808f1a2e316c02c8fb118b601641a5814900f6002c7b78028811f316c02c800309ea0d2c04786d90e0e3e4a147cd3300061c6c6998c5b00b208146968f830e0e1aac03d802f005234d428a80031742189c7be8d411a8a0a4c14785cd09ce17b40e8860d0cee19cc11b4f958006189c6a08d450b9a3e6a0a4c05902913e4e3938374834701cc0b9829503453e460fe8fc49edf08146968c5b000600547b68f6f1aa93df600186271ef93e2e2708fa09f0f316c02c8f858d561c1c7c1c72700063dfe27a8f169ed33da40014f5f9ebe000a4d5c17313553da630f8d42817302e40124149829201ea7b0c42706ed3d7e3158d329e7b05bc7b44f278c4e350269dc0571a7605cc6954f1b875634d269dc05700aa34ac68b89ab85123a923b5c4f71e4d1c6e3108d428d5f1324278859f0a411a5e036815e8c2b17342738fb487cb14547d34369805601ea08cc003174218646a28d41092a139c23083c906d103262d28520803703a408c400380060e040648c5b003601ac69d83798a120142064c0031a760e0429780c91f7101d603a8f9482030d3c03a837e8193006c0808071019233ca080cd3b00361424001838100a30d3c1bf401b8202014469b834b1a76006c62d806700d2019468b8d2b19e605bc28183e50a0a141c69f8d4303de10ac13f837887cb000c69d801b18b60f9469b86151a6a0e142c0c1351a710f9669b81010036316c0348d2b0a06019c68b8051069634ec699808f0db21c1c39383e50a0e1aba1f2c10100a234dc00d8c5b00ce345c0348d2b1a6609d42c08d2d011e1b64383876b00ca33cc0f4850307c9160669b81010036316c0348d2b0a0605bc0328cf300a2000c1c08d3b0a5e16542db85bd1a7e34f40f785330e36066a1f2c003070234ec297852d09b234f47bf85330b36160200dc101000634dc1c48d351a760e0426e801b00160dba1bcc69703350c761e48460820334dc1a580031a7604041f28d3907260e1418e8c5b1a6a34ac30a80630a06141c094812f1a86345c681842501d209fc08c86b70ece1c8c1bc43e5935634ec001838107c926ae09a89aa9e1b06ec26783d91f2d26ae696820581be316a080cd371a7634cc0808d391fa234cc69c8d3b1f56000c1c08d3b1a720e1469a84dd0a4e16541028d2b1a5a036465182591a7a3dfc281806302de07ac4d541019a6e000c1c08d3b07ca04024d5c533032e1c6e2c086d90e0e1daa37dc4dd1f0504064d58c5b02560402368c679093504061028d2b00c634cc68b808f0db21c1c393850306960404357cd4308560de2080c2051a56018c6998d2d1a2e023c368877f0df609d44d58c5b0262340c0808d351eb635041288f90820326ac62d81311a76141c1028d2b00c634cc68b808f0da61e043578d03006e03a438d8100935734b400183811a760e2469a834d09ba0dbc02380d51945081618e82051a7112860958d16863b000c69d8393070a316c78d8d34840b34ec001838107ca34cc69d84a1040a34ec2858173033e068418e8158840b34ec6998205094312846a189ab09b63f324d5cd3b0a16000c1c0852c8dff1e4437f82c689433e1c69d42059a5a34ec28581731a66000c1c084a10a5a067c7a684d9040a350469e8f0d007a00ec4d54f0d80060e0403f49ab9946077c681826d03763c3412889aa894334ec0018c5b071234d426e8f83026d000e00184a100d6316c0388f3c89f714247d444a18006014469d8d3709f6128403380691a2e34ac2818f72894334ec25080029e4f05bc7af47698b9a1832250cc5b094201b479e44a19a6e1da4695850302de316c27d834b00a2345c7e48d39084e0ddc39287430dae037c69684a11a8609fc0cd8d4503ce0cec2e082348943141c7d984a09e1b137426d8fc71a691da6037876889f734dc27d80691a56140c69980671a2e0d2c0288f0d00d2019c1de8d2b1a663e7468b4f0d9a72109c1bb87250e861b5c04741019a82094420f810089f713ec03687699e7a316a27dcc5b1a6e13ec68b4271885609e413847618632056238dc4db0b9a17cc2f68613047a0bfc13347159a0634cc6a0826d04a2107c4a344fb827a34cc0288f8509f634ac03d8f0d011d13ee0378f3c811f09d47c740039a76000c62d808f0a120ed47c98f4d00fe35040948135025e010401d8d171a72340c69a8ca31ec21d8407f408f8006316c69d808f025204d47ec408f9a6e023c1de83bb09f6048c6998d391a6a340c3b48d2b0a06018c20d80370e2a109479385071a851c561a583770e421e0438a871b06bd3c9e6998d390ed234ac2128d430c5235042e6861304e60d7227dcd331a6e023c68b8f27077a34e42138061069613ec69585031f3113ee6998d171a6e34e42858173033e079c27d4f2784e609d47c5471b89863f52047cd33011e345c0958d3900fe00ec65180d91fa5))) (q (q (ReplayFast.packedGroup 6 0x1a403f4d398a0e1da269bc41f15b934d603481fc9a6709d44a74d2d89c60d7a3c0c04100d61e02695c5c10a5d345e03583789a0713747eb4cf38c260c7c0b04ca39d361e423c7c78f0f21316e3c884c9006e1d6c753802a8ed7016c3b54ba189ee065a3c8c4c90a411e1e28780508f0301442528fd68eff3dd4268477b87aa3b8a393c7270d551dce34283448ee311f40a747278e4e0dd40cb47678b6a14ba2bcc579092d07f60fe875f8a22067a3abc32702bd1d5618f815e8ea71364293474f8a2e0142029ce7100a51d3628a860c8e8713dc7bc47418c6a3932398c6350ee10a4e27b829281931314064472d85de3d0a0ecc53703b11cae0b98eb48e530bbc733459b8b363c32392c6191b5908062dc82008e4705b4763471b8c6a3b5a32ac6551da91c562408e7e8c9718d4325417d82da05f20a3c141028d0d661a4835886b70d241ad436186920d82388c2a51cb9066e0b7819a86ef0d2c1bb419782de065a0cac16f0329197e31b865e8ccb18dc33246618c6e198232ec6370cb91c1e31a8e648e0718d474b46478c6a191a324c6350c91198e31b866283470e740d146f98e221be2360c7110d811c063a7874c8dfb1d3c39646ef8e861c92375c7730e551b663bd86ea8d271e1c34946d78f0e1ca2229c79108a51b563c886ee80131dfc00444a38eae128a35bc7550945114e3a08452858f1c0c16346938e020b1a004c69300111ad625b856c89a3018c7c7417b89a205ea079c35301e519ae31d866a8d57018c78c46a98c723b4234ac34d1d9919be18b8e828cdb18ec7694657869a3b222ecc63d0bb106ce0ba81b28ca718ec33646518c7619ba0cfc173033d06360b8818c831705c40c5418782e2061a0c4c171031106760b9819c86d70d341b54371869a0dc229fc63f0a7d185631c86528b8f18e4328424582ee091220bc353082d06160b881848b0318e432b454585e2396a1b6c34d06d90f96289810086df01cc762414982ea052214fc06f1d8102c631d80b0811f0d3475d402988fe39ea00dc11b0049000e0018d37011e018c695801b005204a41b78d32800700a400d83e50036000c315861f0c4a34cc6a18ebf1a81006e00d8d330052345c001854500c20a7c69b41e580d205cc0fd819e83bf077c16681e48af3115c2004545811e00a400d8d3300060a7e14f85791a710a7e00d8f5e84e303dc09d401b80521604014801b02323da200dcd171a5609c4001805f011e00a400d83af1a6a0e042e38d39025e340c07481a30e261dfc35a829f00be045214fc5c71a72017c047827304fe350c28980030d3218946a0401b8b8e34e4014805f011e0d3c0018545025e340c00d827f053d006e02f816f00361b547a345c7826a00a2138c0031a66171c1384545869e151401445c79a2e34ac699800300be023c01485798a3a1c6a2a2c429053f0a7c6a141a3806e068a28ec3b309430d3c14f43e5825634e21b7c36f00050dfe22b83fe84b3138c12c408f8052000c047837f1a7218ac7bd437f811e04c4014411980d204621bac7070db10dbe3108d430a2a0a547be408f800634dc27a8029011e0dbc1c881291ee6345a1b7c08f0b0200a21afc3c907e10ab62868f9a852705bc0f5859f1e150a3e3c78520834314dc720408f8342023a138c62b1a71068669980031a6e00a40d083871a6a3d6c79341a1805212846998d031a6e00a407482711a860d7c6958069051e34dc28a81a084e30d2c13841a182e606840cf82731f221c8c3b386b702290a3e6818d33000634b41af8d2b02e600a419686211a86145414981a1077209cc69a8715051e17343b3860d0dfa0ab412385f30ae2351427086770ce634f42d289648527000c6998d2d065a256c0b9851503420a4c313833d1d02350417c857086d33dac290435f800613d40148f55093e189c6a186d91a821c1c7ad875f1a6a132401b85451a7a3e2c6a2428f800613d41a5872306e9064e0c98758850f0f241fe411982e60f92014cc5b0052000c1d08d35069a0ea469c83951a6e0e0428e82871a8618646a084e71cae111c1b7837f001e12c420b8118850f0d34001851306fe01c46798d550182138c12c8ca283eb1e1c39841a3869213247ae4029834600a469c8c5b0006187c3128d431a8207d469584f700ae0a1c68b828d0d32144c69b834b024a340c34a8368850f000c30f8d430c4a35040fa8d2b00ae0a1c1b4807b1a0600bc30a8d34850f000c0fa8d2b09ee1aac35487070e861c9c36b8f4b04e61a642898d37040b0d2c7b041f58a2a0a2c34c41a38052023e7af8d3880a7173c07984608053023c62d80531a7600a468b812d00a500ae1a4835e805307d46a18c5b00a6068c00186191a8201ec014802b096212947db41f58346023c28980288347023c1a780030d4e1aac35487810e0e1d0c3a9875f0dae068c695816f09ee3d5c0cb8f4b1a8609cc28986990c22184c6a085c7098e14847c68d3f03de15e46798f6700e20d2478d837e83471aac383875f00a6023c1a782051a5a000c5d0817300ee145c1bf8ea5033e0eac145828703fa07d469a8d431a7e132427985210b2a165c30c8d3d1a8a350427081d31ec9014e0018d330e3608146968c5b051e015c02a80531a56345c67981fb03450a3e0478513051e00a6047834f040a34b462d800300f600bc01580291a6a340c1d58ecd06fe) (ReplayFast.packedGroup 6 0xc943284ffd8e721e147a14ffb88fa397a7fcc10b1fe93fde23d867509353fd618281509e8b11ec7a24ff3863619f47f54ff18d0a12727f7c4690e053e162f18f848e5b069c10a872c9fdb00f403f4099813233aa7f5c2f3056a0d027f4c06f03393f9e23d849a8ac315843c44fe5863619dc1a04fe3821605327f0c4e503113b1e2708ec70add3dc62588f709fbf11cc3244fdd8ba6105a7ecc47b0d06126a7eac7790a893f4e31887050cc13f462f18e3e9f9b11f424d46d188f21b427e4c57b0cbd3f1e232844109253f1627484e50b013f0618b822b06853ee60d3821703813ede2a884730c953ed61828ea89f1f11cc38d46e987920faa161c2e30dd21c2c19782c30582070412a86d90dbd1ba636e86e91f1d3ece21b85e10c613ec620a843708613e3e0e082c504a9158639984228ab315842ac84c09d13122c7c74e7b861a19823b7c3151cf51b5e74485ab08961b5c3b74fab8e021df27d4c57b0e813e9e2448f148e5f105421b860108461cbc3304f7386063dca138c11304e13e862bd86629f3b138c7eb4f9b8daa181438847359cee191a350c6a10e69356623e86bf02a2010c04d8d589f3304cc24c4f7388f63dca7cac2fb056d18be30186610e0a18ba7c9ce4b0cc53e462c5820c8d831b0439a4f738cfe3dca7c7c6010cc13e363c486469f173a6424181d51d513c9e17a82271e4d3e1e2f286309f0b17945724f838af63a227bec40d0e813dee2f085e314bd3de623e8f649ee715947544f6f8f1a3db638084929ed73c542f087930f0a3bc27b4c46f0e053d9e13185709d133a2433146d78dae0f6a7b2c6850935199631b860b04761992749ce9304a93d863c987850e053d7e1378f5d85ae07727aac2d303b93d2e18d867d06853d1e23785e10c8d3d0e2f085449e7b18c4382c69b0f29199638286649e4f0c5c1a14f1b88fa34fa78cc60b0cc13c5618886030cc13c3611d86fe9e1703e40a34ee18d361e2276bc73d0f311bae3c586eb07b53b4e0ed81ad0ad5342e0a28d0a9da313842f784b70ad5061e26f81869d9b11f40a94ec9862a0acc1a04d1789be00fc0c443b5876a345a0a5c0430222052c2304e4f80da393a759c06f1d650b1e0f986e7058d1d7e037875e9d8f12dc2f94ec58dfe1b6c0e04ec389d601340c44ec1808a06226aac0491aa917462e882449d7f011c1b54ebb89d601341b84e33862a3a02715c1b305b914ee29d81b29c47118407784169877132c278859f06c630ea70ac04904ca1aca6fec4eb009a3f5a1b4c4f106d1379626b8eed1dca0f3c0da8f349b77012c7ac4dad87ee11826c9c4fd1e79356608280249aab137c6a4c25f0315135612784d49a53135c77644d589aa05f2295c5090a553446075815c992b13741db852c8013002464a80e11c2933f628b819e99d33bb474d8520987700c40db8ee48e33017c13a81988d6713a40c546ad89be06221b1c6c90eb614821adcdad0a4100260048d9301ca385214fc4eb0315079617a833d03470b4c0f04009801233f40678e14820701041b540ff839a0622074c6c9054e05f2048c06b076a01fa01ac11302b500260328009006a379402083b900fd00d600481a3004e00fc01e803b1a92344467484d7026a04ac6dd8d29049a05140748ec302f900260328e2303ca344401a8e2b053e35641ad8de5006e106c0d1803f0076352467484d7001236ec126817d0d961ac40a281028013135c20d8037069205bc0948d2901d2017c07f86ad0d661ac400486cd0e323b9404883608347019403f838103450d6e02083bb00fd0796032803d00fe0e0409781a31b7637941dd862b1c55068e03280351c560a7c6ac807f076a0ef46fe8e230346355438981e51a22048c6948427187607e6151829d04ea254a0f2c03708360d6c01583cf09ae3d3c0e68d48806b00d40d1c1f91c2900d670a81a3010200ec032807f07020d8c6a484cb006a37941a683b9075e388c6fe84f50a421d647748d55040a3564694817303f604840ce403586c63524032803b00fe0e0470a81a3006a38cc6ac84ef03c90d8e032803b00fe0e0470a8081039a02ac0c484a506c607946f280351ab1393608582fd1c7312040a84e338072132c290875b1d4e1b247768ee5079e06d47a74c3b825e36ea0d1c5a91b2601942ce8e331c721654040803b1876068c6f2834d1e2a0ccc19c815d1cfa006a0d1c5a91b2601942ce8e331a6a35641fd8dfd071a00d627b803506aa01fc0d187910b5239346c941a38eb61d647538e551aaa37f41d98e230346344409781231b76127c6944e4d8a3616542ce8e331c723c54199815d07f61c7609583be83f3036c6744035807e00f401d8d491a2233a43bd8ca30e3a16742d481f91c6638e46c98035040639346dd478f89ee1e3a1f9c6f105050fbe1f7845707e53ad6281806303d61c9a759c2090a223aca3afc2090ebd048609080249947328c3bd411581d20452102c061040939ee159833c8397072c29c8e7a9d4b1b841634e97847a099a741c45b080139fe257856a9cf7020c0d94e6786320d0a732c50509b216bc2944e5d87a63b8a72dc1e70461395e19082dc9c9b0cec2dc8234893f017c24f478f8ed616a43c743699e2e16741b44dad8eb2355677486aa8ef700cc3bd4d458082350e26e836c9a83141c2964d3f85ee054269ec401079234ee04280a880d3)) (q (ReplayFast.packedGroup 6 0x442646c8603121d441e4928223132514ee23f856306bd021e043853aa20b120c7da90750a6e02c2881c5dd0ea114c62e685310bd9428e73890a2a203025c2a790ff88da1b5a325c5e10c953b6613590fd1db1217e738848110bd3b0687e8ec104cd43f613384e904d543ee17e810f04da01140a64ce58af643ec6728d96a1cb0f24200858321c943ee2a6857b1b2a3a546cb464b85de07047a0864aa0c308f483050e38792438a37ec2ef1e8d11460468e9e87b7070476286e308a21bf41ed50f988fe158c2c0447588ea025436b41f186261b940f840bb861e392c36a80bb0dfd438618d90e0a1ef0d7c1f590f5808e3ce2879c31b0cf63faa878c3d31a5143be18990ed8af607ca831c61320d1416618c90629b630bbc6d88f4120b1391e18c8e46a1d7144c30750e9861e0c4c55850e786323a02715c45f01120f2c71550e588021614260902121c7139c1f550e18cf64262838d07102b91b5e206821d062615ec36b5067a0ce258a86fc4831fea098c2c050dd823a056a84dc4831d3207542c0425b85ae096c0ee50758c72412c058850d213541ae83a896283af075c0aa4fc98c7241aa12bc30f1f91072617d82570391436e17d817f2165436618c8340a1af14442c950d58d020d12869c90b0af622e2868c0bd02b5433e1bd8402a19b156484484c0a197180455550c9870e31e20e4c1c905b9410682081da8d2f1a5c0ae50c785f6043c04f814ca18b1e0c861ce4b1e31430616b81daa17f141c30745ad8822147c2d650bd882e118285dc3131d1142a62bd854b081a1d042d582bd0eda057c37290a8a17308f485bc11f216e4122850c15d2142057a85bc29b0a2a067c0378158a16b14347b8860ea16700ec0ed50b186320cf2060ccaf18be030467a50af89163e82758c3231d6142b6089815c8e570c9c39550ab85ae09ba854c0b303e5429e1728646889b11343304eb18b163ac2852c2d1047e428e05e815e9f93180c7e440bb8176197a850c11b0179427e2c09017036306c4844509d8c9e39c480b509b9ce23b3a84cc5870ca11aa62b186a8a12f04b40ae50958b1602fc7df508782ee421a13dc63f035a0b720f8c27b03e1006e08e801a997b019403f4281a00a100205ec0bd197902ee16281ed050102e605d80b8a12705fc086826ca1230aa446c508f8bda09a2846c1e30b7e076a751cea30aa52bc627485ec8fff4094578472b8e5601bc0af45d9848217623fec7fd0ffe1302845c54d13ad42261e5853ea10f08fc0124f89841a3e241075085808e0f1a83fc15120fe054a841c0451e7142063c290249f1301bc7c4507f808602aa83ec15302a2010c79a507b84820b7283cc4a9094a184a82ed05d04dd41de16e8e7d035a1302815c351205541ae17d906aa0eb086449b50738ba61302838c11305052c2e3c28b0aa0df021c0d9506d844a087c4f54b0b85ca3d1c585506b83ba095c16e5069864e19c2833c225132541662a89058a0cb0a340ae50638166057a830c31f05b903fe02280fe9fbf152c7ef505f9d86062401f83c6a0bb0b5c0f1505b8a9a365282cc0970381415e2c18585098140ee17e81508c5f0c4431742058a060812031c38d00c540ce2df903aa05f13dc8174f6b89123daa1b4c38d06d1328e1cc8ca28f1f0e643c7474380be1d0a808c4e720213e861898fa09a5b0f246964e6b890e39aa7f2c05920653e2e1818f8a9e330c4478c4fb788f20d7a694c0391a51199e28686669cc70be47f24db185de3eda6d7c2e51cc509766d886190c42187c6d740ed84ba03b2804c483201135161dd8d448e9f01dc3a750558162412c72c850d0c25414e0a9901d01553c662458f18a02338942409010a0a30c8c05f8160a09f144c0284d2d9a5a0fb26acc3011ab109ee72586630cbe113413d86fea09b086c7794e6b886a39aa825c3270ca5412608f831f052d411e2c380b09ebb0bec7ae8268a04b0b947a34f758ad21aa21f1c32702c10f761ee83e308c12e86270902481db03b42e8471980ae2e82102c2051eea1c627d1c4e11f450a3e123857080c7018c1b44197851e065a822c4c9073a0a4a74ec4d71d391c9e03187269d3b00e474e50438072135c77250418ace02a274eceed1d3a3b92393c5030e4d40f62718047207940fe02b8292a07b0f9c1b846678a6e199c2d88592a06b011481a4fa589b23e9281dc64d20730cec3445037809a3f823a9c4e31c4916f62de850b0ea540d627281d7031114ae2de84d90a553f860e78fe0a0670e2478b503180960442817c4c50a4133f603b8cfca05b07a448b502b869e0ff2293c4d90ade12bc29350298a1614a2813c06305250dde02c8376a04b14dc78750238ec61b3c776436386c61c8a810c5570abe130280fc17502e6082a80ece9900863fd280dc365078d40661a6835107d515562ae85550981405e2f485eb09814056243848915a1404e25884a50be53c9674c8483060a054402183711e4a15742c0501189ce36ec7eb80a102a9403e18c83270d1d40360b287aca017374464283891bd9402618286148dd711cc3758fb69f6b120c7da4ff589063fd2803cef504cd400e171821320053abe2708eaf0ad93fe62418ff89fc70bf47f1500580e2014238dc4671ede1c6a801c1a7038140062b183ea8b13173c20b43258cf2162419247058cc21c147c3c2ab1f0d3ffe3008fb0864b) (ReplayFast.packedGroup 6 0x35a2346ce7d05ba1a340434591864e18ec1828e7d220906be0768591035d1a3605e8661813e04240a6429190be21dc439913b107d03c614880f08b2303b40ac82f721b20ad482582f721b20c9c0ae828d0eae02c431d80f105ba021c0e88125029905660ac8660858f0fa462780d918b90b0e0698c86834b1eec0b1883c82b303b40ac904b05ea0c6c1a0815d051a1d5c05980b10aee3c9c1a1821112aa224449b82c31fd616440a0830f132a25240d2863505e208ec1634665825205722c8c31b0c76140482a42c38636194c336850d05ea18ec0ae90551b4e175476e85c683e339c48398460835f164411a41598cc206bc07682f9063605641a140f181e2071a0d7c1af0cbe03b40d7904b0162396419382c303e2143411b906d0a9a390c3098d95095215b2330c96302c6224232fc90d02c62b52161c9c702c622920f8cad302c6242a0e3c5d5048906be076831b1fd6071c4d781af14fd071e4ca80ed0636441c82580b102b214340ae83451b4e178c6cd41afa20e03b418d80b102b215dc0ae83450252319c07089930e6222420acc591046103b64cb81f10c7219842418fb5203a3fd474c8541020a02340768f75013605647568e7121ba203c42e90ff10d1056674c809b1fea041480e887110e64372076c1f10cc23a647fa810501ee3ed42a0900909c2176c7fc901d0906197c0e3863920da03b47568233011a150472c8e7102b2365c2bd89a313f6452c16141598a6e15bc2c984b50a1e02f42ba40ed9d3202347fa810501ee176c7fc901d060a18e4438887313d6199451d847506464534076815905ba06bc00d466594fa0b8480186df0db2396455691171cdd1986756865f02c6071c72c8235121d197e0e3896284970ba412544759fea04148a6875484f73ab4119424b88e23c2a0e3c1f105f23b241258f270d7a3dd44c9863906323e2c1a08343054609ec2a081c705ba08e423a912502ba044c14186f30f2a198449b44759416236423a8a9e84f70be418c834304220d041518ec90c223fac7c58f270c72171c809815d02be044c092811b0166174416e827b034a164c32f89fb149615ec8928e3c8cbf1af432f823b224a0a0c37a86e721da24da32fca0b11b22a9c2bd80f91a2511361188e6684973ab40f882f9063208c41a141f1932a3ab412581f10cca0a8c58b8163061a0b94112832f0e121c2c72587851fbe197c22680a50ffd113617282a3061a0cbc38587851fbe1c24119844d20b6275a226ce591c9a113449b465fa1a6197c72c91088ccb2b4c186866516161e4a0f8c9951d5a07c44c9824b1cb22c5c0b1822505ca08d43469091014a3ea258bc24b12c5053e2408109029d07c675681f0840f394c78c41f1849641b44c98b170466058c172868d1cb207c41038d95094e33947268d970af6452a103c54d2116081c72689ae83e3229446c81f111711db617282a51ed23984779424b932a264c8a8876d1e4e0bd418c834304220acc35e824b014a0ad42b88e8513f642a45344e858c220bac74291251fa1092e18c82a3056a252449b86bd0496449411d86610f2a1bcc838424b91b2092c55551518eda0bd486c4fa9926e3ea44be4e8594163ea454f476d93260c647f58e59132a249488382ef0eda292c0f88ead13f51db62a691071d5a08c48a88d94858b069c162424b9d0a42ba0f8c57b0c6e15340d381f10db61db47dc80db0b5509260a082490496051a7c5cf8b1ccd454e18c815c84ab0b8412a51519d5e33946cd8d970bc615ec51e514f8a9a36ba0a7c0a1029d453680e80b8a29727ec1528a0aa2770b947be5117a27629f2226c57b1b2e17c46728d95222e153422689aea22f18dc55789ed034e07c2226c54d1ed2278205dce4b0c6e113405d50dd817a43740124ef78a263bda74ac1a705ce1a4a733c2f71ccd339674a853722792c5e4e38ad515a62b5c50c823319c92c068458b0113da153c58b508ba22e152c8455117a22e27aa8a4ce7d09021c541e48e7521453dd61818f74a28f0c0c16e514589ce17ca83ac4e50ad518c630284370c61156e193863b1cfa3aa42ad90749e1b0c3c78651438bca2c328a0c5e114e542d62b286b30b8d3a9685a8ea514ad42d615582a7151d407e19180bf203d243e884890f1172242c869821d216944fe01d80a8a27b12942c946618626198432f848b0af62c4a85acd97216a367289dc2a5155944e605882030ead44de07c85e504a944d628484c0a1ef11fc2b183c921ed44ce33990469f0f10dc7c34ea58552292a125c24d04963a940df424985ce092235ed0e914160c4451f46659d122c4a103c9bd054a271a043c207010d0b16187857b09161992124c6b90d7a1bfc37082c5049206fa898c3110c163ca478c46a38d461e0a897c4e5007e062a896ce7922573a1c744429f809a0a7a894c4db0bdd3ea62068fa88d6707840ee80450d65449e00f80110151432e022804304cd2ac689290cb1561449630186051629448e3018f3ca243005400580aaa23f008400980a6a23b11fc1af4069807601a288dc52306f60f0a88cc10b1d823f8a88bc55115fd416e253905b15fd41b683689c704462b4a88ac4b7095e184a346c68d1ad1444e270856ca2230bbc111854d0e523d04322510f89ca15b2886d10b1e7132ee65d8cbf0c4e339a65dc61d0c3232ea83dc63d20f5442e021804504d9)))) (q (q (ReplayFast.packedGroup 6 0x16141fc87ff091a013c569452582e2149242fc2fb13d506ae17d834d035643e41308525202d06ae1a682fb1d7607740d582d30096365a027c04f0d151b2e241858082af1b2c00285b91c8e00143ff83f915a6123434582ff1e6608a47298ff5203a45241a980ef02ae434442dc1690fa9013e729848306a6013a365c2b5000a16c43ff848d0d160bfc358d0df15a51a4e22f83fc8c9f0bcc78e45e99a1a0514669458982e205d48464555874e30ea29fc3a11b9d123e2478ddb071237d2292c17503b914661c38c7a891f0e541d08dc4885f119c2328ab887ef13942b943e9a2163cd21b8c4e71de90d9628b9020800b00143408ff915a5001600287ff091a1a2c24682b505e621dc223813f20563172132c40f10bd098e0478e250d2a139c136425ba1621a2a114c4831d32020482941f789c23d8c2b941c589b6137c13441b188d6119c23288ec800b00140d8822d21cd02fe30188d6800b06c417d80bf000a3cb43ff848d0d1615942c085eb038a07dc1e141c5891a1ffc34582fb0aca3cb42c085e90bd63ccc2e08523045207140fb825b01021ba4054425b85f607841698e711c79071617d8f2d0b0208a42f485eb207609940ee82d3038908a617d825a83ff119c232885a838b40ac71e41b1817e00140e283c30362138c0fbc28706e106c624687ff000a3cb405f81b11e7207141e181f70d160bcc761834d0b8a0d7c19d837110ee139c852826883ef0bfc7af858106be17ac1b841c5817e06c42e08f39058d06c617e80bf000a3cb40a982871e6904e621d844110c9045e3e5821f0fa902fe00280bf05f605fc09c83c3078a011c025908d05ae0b4c08b4139817e05fc17d80050b8216ec0ef81dd0086011c16b82d30782045e84b8266817f0014008800b002604e41e1836506ce012c02680bf05e61a0408b85730b8a0cec7374117896e17b415a826c817f1ffc246868b017e09b4326842f0b8902fe24687ff0d160bfc7998f2d017e16fc117858103fe045a05fc48d0ffe1a2c17f85c50c9a09bc11e82410aaa184428c80bf033904e624687ff000a16ec2918525017e00440098f2d07fa3904260824101fa1a2c17983191c5503f6008801305fe013e80b8580800b03f476e85c10b7e0d3c027833b045608b41798681066621dc850868119fa0bcc1fb83810ffe091c246802702ba04e41d581271cb218440d8848507de44340228ec104723bd42618165000a2254441888f112622040e28637034e0c4c30082ef0f262cf434941c5910642ec44741b1847e3b6209ccf27078d013e24687ff069e0fdc1bd8edd0b7e170407e868b1e660bfc02780bf045e04e41d58f0b1e4606c40f18f8b05a605720d8c48d0ffe1a2c17f85bf02e206040e190cd0bd2160422a85d90307396430841399dba16fc2e080fd091a1ffc345804f017e0f1c24687ff0d160bfc79985bf00e20fdc1a7822f030602dc843813904ce09a432785cf1c4504e624687ff0d160bfc7998f8b02ba04e4169826318ba423487c91268307073488e8eba809f0bfc1bd83f7069e00441f483c71e16013c0ff822903ee06c40568d6920f6060c260404f821a004417f822f02fe013c0e29089202e424c13782d1212d0fa6008804d07d210be05f822e87d30bfc0238b1703c606b480b40fd85fa3b742df837b07ee0d3c3ff848d01fa1a0424185890b02008c80b909f0a7e06b411740fd85fa050c76e85c106f60dcc1c087ff048e1234345833b045608b41998cfd10d2183408591191c9a3f8c09f8137047a3cd488584330226009c02285ed0986001407e8c851912188463440fd891e102c4c1897912f6254420a8f191dae10ba002c0e1000605f436586cd0d623d4403d800500ae03f4682410f85fa043c023814c858f0b1c1f480db01ca312a7c5c0b70036055c73e4edda1ce3b745694f0b88fe0faa6cbc01102fe3f240d690171b2d08fe11f8f0a9ebf15742b183709e4f003c80d804b009a12141338f0b85b2090485e4edd8ffe12347fc90e70d153a1624083ea9cdf401c13645898d16394c24185890b01394e3458f33090611823ddc32720d2396472987ba9cc312b425d85729caf41a419383e502b9394e25f84b50c2538f617d90769b4f11a4235846511fd36866f58e03072a320a6cbc2fb1ebd365616882c904dd35a6086804e9a5f01ac691c03f00fd344e01f8cbc99c318ec11e8e5698cf05944684c5d821a041c05e4c4f89ce17b258bc2fb008e012c82e4b0b89e214823ffc7ff0cf62b4e0b28169110d2ab60b48a3b8876110456244b180a212c420b49eb8356077c0ee80432155247620588de921f085450b490b907e242a486c46908ce2b02485c92d042a247246cc4b1094a17b243bc17102ee12fc256908e90e732bc0de8d2e90d30bf425b906f20f5217e205896a90bb11a4233846515e9116e22a80f4880b116c202483f843e086448b46eb8aa20bbc37547ff8b0e41a417e863b064e39f472c8fe30f76027c17e863b064e45243ab80b720fe161c8348ead1c8606cc83d86130a263cb23ddd0a10e6312f425986128dbf0c347298e888d7b0f842828ce08d1b08ec74a45d589d217ba148c291228629fa148c5e3228106be6d58d23085636820acc0f105b903b60ac80ed0c76412c05883270aee14340d78e670b221d5c0ae90670522396408d86130baa1a3417e8ea5056e) (q (ReplayFast.packedGroup 6 0x427e3138be4a1130b54844428b8c7a18ec28a828b0c1d41968328610a13b3dec4ba509b825a424616a815ca11f10ac4b7508b8c0e3ef2844c12b02b93b9e14c8ee69a9301246a450878c32391c6135077986a186462350738a46261a838d1030e25388e7748fe4811f07ac49740678702019c838808f1c4641cc1c7838917e941ce59883831659388e033838120e2023c7118b2f17e60e6c6025071870237f4782c45f08b20fb481a83ea9a473c1459883951809019e16a8d2300ca019c0b04d238702348a836c3a30716301a833c1eb127140ee7898d1517f13d767898f5c8e0b117c22c90370e0a0fc2711d0671e2640ec7118bf8a0cf40ec1c08dfd1f1718f431d905d1f16300282ec6210c322f7c2ea8bfe8aa714cc2cb8552a0b7186459d503ba0760e641d083811a5e2cc2811cb39164e0b6c16a820d20462ca20cdc16f0b9209fc2518375033540ee789903b166a0e046974f1382e2137c789503b87363052811c1eb1255408616a815e9cdf39bc5f6862517c9406e0178e5c818318fc31e834f01812bc631e863915e1405e31e863b0a2a0a5430b50138c7a18ec3a650078baa2f0c7ef861917893f7e31e863b1f153f460718bb89f9318f431d90ea9f532cc41d18b329f17144c3064f6397fe18945fb4d9387422fd23b5cbcf0ed6364c5b4cc19180a0fec5b445d58c7a18e42ea436998d2015c5e683691ec62f621b4c4c70c322f6c2868bd706d22f3a7b1c4eb0c7a18e413085f48bab09842ea4f5f8a1e301a7aecbd301c63052793c0d517a538ae2d98e2a9e3b18f431d860c9e2f1804624477f8efe1ac2789c63f0c7a0d3c89a4edd808a073479a4ed98c7e117c22c8c0117e63b061a78ef69cdf18ac3138c269ca7189c60d4e478c7a18e42f64e418c42002271ec3d91dd938ae31f8639039e443a711c3811bf9379660183891681374e16782d50c7218ec6cbc33d0d11357e31e863b217d2fbe6af8bf70732304a59ecb3d17de189c6224b3d8c422cf26afc39d07462fd268ac4eb1df1343660e862117c52dae5f8862118912c5e5b58b169a0b34141c6839917e53416602838717e92c5e58b8be499f3125c7994ca597ae16745e74c698c7e18f40b8834d09d61302266c4cd08320f4c1ac4c5998b22ecc5ef84f70f2216a45f14c59869e18fc22f863d08b205c462c8ef70982143c6348621180131a635786211881316627284e918b213dc3138bc298b30324625c627187130ee27a84f7176d2dae315861f17dd2cf630c8bec962f18846144ad397762f443b58b6a88a70be422941e980b607a40cb486983723292433c38307a6133c78b80011dd9065e27b819690bf11e424d477d85ea08b41a141f3857a07ca39ec24d049e3452397c7d30faa0a943e84403997a100a382c1cd1d851ac62818f128b370f6401990230b35190e6b284191abd185686c834505ea08c22f5ce051c2610646e943618d9e0d822e3c2f90b8d114e341861487a31de485342bf888217842398635082a121c7e387450e8e07d43c284210c8e190c15f83d108a5176617c86810d511626152832e8b0b1cf43be456185561b7a0ebcf690bce15820e4c1c908b2075a2c1c3032135146617b90d8887f00e46f241f989161cba090c11303f101b6036812088730c3438243f5895614b21e6c31114050d96186830b0612283a132c34f02e60d9212dcc7107323232120c2ef0c8d06ae0d58851086a213a0d5c439087e219a0c0c7b70bc21f120abc0e1019e316209ccc89018e33e207ec45f0801030628b84c0809f011c1b6400581fa16e4060848d0ffe001402781570b0616142d882fb03020dfc8588138830316e417d85b10a4a160c2c2834f0356060480b825a83030bec2928f5d04d6060412041ab824e056a0abc5b905f616c429285830b0a3f6c799868b02ae427422a848308fe0dfc42f834f0302415c15886110bb1013e02780fd0b72030417d85b10a4a160c2c280050ffe12347ed8f330d162c5c0ab909d08aa120c1bf885f069e060482b85eb0bb1013e07e85b50b7212343ff8005018216c42c28583078e0f141fa804f05f642c417d85251e661a2c0ab909d08fe21a2027c2fb0a4a3f6c345804f035506b626081ad2199075e17d825f03ad03f624680fd088e00147ed800504ca100a1e5c48f0a3109960028fbf01fa0f34060848d0ffe1a2c79983cb0eaa09943088da48797159417d85c10a12100429284570796055a28ccc710a3232321e6c0c1091a1ffc345856505f61ac207ec0051f7e03043ff848d219e100422b845f07960f347ed82fb0d1615940ab80fd0b123fe405449eb894a0142060c0051fb603042d88fbf091a1ffc2df868b1ff2219605682c68bd70f940ad40c1800a03047ed8ead045d0ec617f85808483090482b415785fe27aa060c8651c8e03042c185850ffe1234345813909062b4a09cc48d0d160bfc799858110b64272060c865000a100420185c508ae117c1e58e470a1200143ff848d0d160bfc0ab85810bd64274296817507623ac409c890b01812c5e17f85830b0a0f2423f90f91e16438c07e8fd690cb00147ed886493d742742c0486595a600143ff848d05fa057c86f83190d15007600e800f0155055e7df840108060f2c1e6850901fa02aa002c15705f600142dc8865056a42c2434cebb1eb9219600285b902ae16c417d85250b06) (ReplayFast.packedGroup 6 0x19c31f863d02e213040c484f9039a2f2c2e283d306f62b7a27cc18b02e2181c01f8189036a0d3c0b884590c7e117c77b84c50baa0f4c2a987630d9e1dec72e8b5f006e187c84381311685046601f85d50b3214cc2a0806717f2133c1e987db17a604640c480ff036a151c5aa411989d204641d98d2e823330c42ea8bf907a6133c1a485331e0a019c6108419099a215c38985dd0ea213f427c8629177a30cc08c8be68bbb106431c85dd15e91f6e5fc85771e0a019c10885c515be0ecc61087db09d230c43eec41915e51f6e0338f0515be08442bb82d502e2030482f8bbd1d2207ac513479d89de1414283850b1816303c5db85330b9205bc3a846b180ae065a304cc390c323f7c0044607a0ba3b622eac18b180a3c4c60a85fb031630147898c15069e18fc22f845902e213a477b85d51a190fde31f863907ed17ee60d85df8c32165e7ef8c1c8a8f3a8c019454388be165a0c2c1cd030a397c056425f8c7e18e483a42038a0a164c10183fe839f18fc31c84e5039e15ca02ec05d1efd062e0c58f0506e618fc31c825f17f613942b586930b62300a12fc18b0a86129412f8f1d1801097e0c5825f17f2131427a806717ea168c29087591e0a0dcc22f86390c76151c5bf8bb50b2f1d7c1ff454384be062c5fc854320ba30022a3cee91caa0d2c0b784d10d62182430587511336151c4c145438316097c5fc84c517ea18fc31e81710a86130428a850d176a018c5fe454384be062c5fc84c509ea019c5fa85a30a421d64782834b0c7a18e43f7879d0fbe151c3a885dd09a717b45ff425f83163c1431f863d0c7205c426f84d304be300428384c10fde1f7c2a587ea8a471414349425f80ce062c26f84d317ea3c1431d825f07ae2d3407f8bcb0b4e266481486030c021dfc5da44d386e6300c135c5b50d25097e31d85de83173c141a580670c7e18f431c863b02e2062c01b825f099e09ac26f84d307a625ac4c087df0fba260c77684c10e2613bc28285070a4625fc2cc8543188217ec3a844d384d6137c12f818b1e0a019c0b88e470c7e18f431c8c1b1c8a107c5c389890fc6152c83984c084d7097c0c580371e0a019c31c826b09d2165c27a84d31836107c4c489790a96316a269ce5d1d36134a2cbcc1518620f4c20f897884d7097c267818b006e3c141a580670c7e18f431c863b02e21f6c1358c1507a626043ef87dd13063bb44bf854309821c4c2cc84ef1caa30bc3a88f0f0a1a2ef4619860709a109ae3ed825f1e0a09ac1e985a312fd09ae27a825f099e062c01b8f050696019c31f863d0c7218ec0b8886701fe09ac5a8859707b200cc60c89810fbe1f744c187130a8613043a8850d0bf63072433c4f504be062c033863d0c722f3c2d288668fb7097c267818b006e019c31e86390b2a25b427a852118b61d6c20f8ea71cba1f6a4b6c59504be133c0c580371e0a0dcc033863d02e230541e9896b0fbe3bb41e18717007e1bb40c481b51f2e415c617426b899e13d4290875b1d4e39740198b5084bf062c78280670c7e18f431c825f182e13942b5859504d6305427a886798b6107c3edc5ed1835097e0c58f0500ce2bc45908c4b04be107c4b687e31aaa30b45ab87db008a219a6aac63f0c7a18e40b8903509ca2d5426085230ad5312e1ea8979083e30e45bf8e6518612c867828af1031613d459083d5194625e42d4859d083e2f6461f8e2b18712c860c58f0515e213d4033825f083e25e42068c5a8faf3c3c34945df930618044bd44d389ea168c3c8425f987240d45ad418b83163854782837300ce18e412f8c1b1642134c5a885df07861f5a2efce15183618e42ef8c4b182d177e26f863f0c7209ac2b544d39c2a306c2698f0500ce18fc16d863d05aa18e40b89035182e38f45e785df09be35547228dd30fde130428585051772083460c81eb1275374e31f863d183e374c29184c10bc21f8a722c6390faf25b42f089748bbf0dcc1a58639182a0f0c27a85a512da1f5c4ba896b0a42177c2a38e449c7b3c141b980670c7203fc0e684df078625d44b58551123d2c8612f8b210315312e1ec8b87930217844bc4b21825e385460d8be3026218a46094033806638f2135c5bb183d097e0c58e151e0a0dcc31f863904d60f4c1ea825f09be2c843ed856b0b5e1a4a3edc4df00ce18fc31e817118722d5c07f8bd50fb613042858505177e3ad461b47db8fb61f8c1de841918452c86024886789be219c81a80ff166e038c5ea4867963a2d5c7f080e31691097e1ea83d31c2a097c4338e15206a2fa46258c2c90cf2d2c5ad862716a9097e70a837300ce18e46a4825f09ca30e484e8133077d09ae0c58f0512f209ac0998f050c7226042f0818b1e0a18e40338e150c7e2c8461884f510ce30e481a84e50ad62d6c2ca8ca290cf132427a85a30a421d6c3ac8ea71dd2219a5bfc3730d252c865f687df0c7e18f416a82d902e2137c260850b0a0e0a645e18c4504ee2542135cf050c722604237863b13061f7c033896b06e618fc31e82d505b205c41df84df1aaa13042858507053225442f0897b062207e20c5cf0516fe09ac0c589790c7226042ea8efe84d70f4c1ea8b85206a2d0a0c5cf0516fe2e1c31e86390bda2dfc16782d904d6062c01f80451642035c5a14b87859e18e416c84e509d243f45c28b8707a625e44c085e712894296312862b17d9))) (q (q (ReplayFast.packedGroup 6 0x2f5481a8b4880ef01dc0c38fd11761061e0178c690a1a0dcc0718bdb0c420da45e44077805e31a4286829f167e1884595826120b501360178c6909de13ac033845f02e2150403b8119030e013459a85a3098a062459783fd0a220d6c593418996520b6c16a80c10a1e2c9c2e28b39041a419a026c02f1d86150416d82cf023207840c4802f053e01341a6845f05b211740b883ff00ca020475e8c5d003603d20c4cd15005d061e0178c69030b3c4c29140ff88b233e203ccb6b186901de03b8079005e31a407f81191eba148c1e280328233032c01740ff8066146c03b8079005e31a41bd83c480ef00bc03b80cb8e0a3aea03bc02f18d201dc2888033075613bc03380cb0b46131429087591dd2038c5e686ab1761032e01780cb18d201dc286851100660eac1db80670c76301c5e98bbd1866169c4cc898d0c160d72065c02f00ee13ac1a6863d02e2415a062c5a30b3230ba03bc02f00660eac34940339bfa00be062802f19fa01dc0fd80c51e2600cc2ea80ff02e2031401780c109d200cc2ea80e317b218647ef8bda805f00bc0628f130066175403380cb01fe168c262811917962ed40f4805716ca0a4c1fd8bfc8233175401780670066031478980cb01fe168c80d8ea70eb640bc5d8900718b103fe0718bd2819703fc0628f130066175478280cb01ae2db476e8b5481ff03fc7c580c481ff019c019802f0baa168c80d8ea70eb640bc1e98f0512fe1e442788bc70b722f02017c0330baa3c1401780ff17f60f545ab80e317aa3b740658b6e81ff00bc0628f13069e00cc2ea8f0500ce18f40b8903509ca073c12f83f70ab2030428780ff07aa2d545ac8b49168e132481f40ff82e203142728f130316181c5fc402f818a3c1416d82d502e200bc5fd81fd09ca073c2bb80c1179608345da81eb126100be07f80c51e260d3c0198f05005e30b40e78f271aa900be019802f018a175478280670c76132477187131d4e39543ad89830232097c266859516150466062803302322efc27b8057033209cc3018fc9001104660628171018213a430440ff9e0a019c4b540c5806601e42ea8f050316019c5f980c5078603fc6049035169e0f544b540ff83162fcc06285d5006601e41e18f0500ce03461e9896a818b00cc0c58bf3005e1754782806702e2137c0688c09099e0f4c77687170dda03140da8119181603fc2ca83e0823316647cb40c583162fcc2ea80d118120f4c019802f00ce133c77687131caa137c1a4863f0c7a05c40c386ad00261304283850b0f3a303c5db8c0d1f5a09845f040338baa3c140c58171018a137c7898bf30066034460483d30d2603fe31f863d0a0a130443085b5182103460c58f131e0a097c2dd8c108067062c0628f1300662f342ea8f050b2a169c12f8c08806703140c58f13165e345c0da8bf309be175478280670c7e117c31d8171039e03fc6048b4f099e0f4c01987170dda03442ca85990406302a068c63f0c7a3e5c60585050b6e218426040c58baa062c0688b2f018a036c5a740c5818a00fc7828459030903162ea818b17e6301c0c48c0907a600fc7828067059e11640b88bcd018a2d3c08c8bb70f1e1f7c5b3806506b104662a18692818b168c264859b018a0464605875f16cd06260c58bf30baa3c140339035039e097c5a78bcd0b2a1dec753875b018a2d9c08c875f0d5e302a08ccc3b194503462ea8f0501a204640c48b37165a40d412f84cd163a16542788ca2899b0d3c2ea8f050c7e18f40b8903509ca097c260859509de143c6518b5883fb0d3c31f863d02e22fec5fe84e50a1e13020c4d089069e3c1431e817115e20624312861f1872311412f83f70a2615620c4c34f0c7e117c22c81711846309c27286191dee30a208cc0d10baa3c146169035039e2d5406e8bd281a3046427c80d10aa630ba068c2d501a2151c5fe40d180d60b5416c80d119fa3f0c266818903f707f40fd80fc899b14740958135053506260b880d1018213a40c48c3f0ebe40820c4c0d10baa0f4c2d185411e0a06242e287dd184906260c4841f08322e040978bd1059e0b545f2833d065a25720c4ccfd0b162bca068c5d507a6168c2a0834f1e0a019c31f863d02e2170c0c4850f098213a40688bc3099a18945dd44cd97860ecc0988d3716ed034627b83d30b4613144b5852107661d6c3ac8ea71caa0fec56984cd17b203445b945c38aa6175478280cf01b62dc476e8b588aa70b542a3c3fb02bd13e608c834f0c7e18f40b88b351672143c26084e9041f2cec0e6c6191fbe2cfa08cc5d50b32046459a8b2d09e20734594820f19462c72107c5771e0a3b7407e41cd8baa046459683d30b3215dc2a08f05042206262e2897e823317542cc85770a823c140338171007e04640c482110b8a07341e9897e839b0844262806b0b3215dc1a782db059e0b5422c81cd06b2083c5b28cfd03d22ed21acc0811e4600940828150839b08442a082db059e07845a683d7037627620c4c119031213a469783b31ec6019c2ea8f05031213a40e681190aee150422c86390c760ecc27c85c306b2429419d84970d150d662ea83d3069213c426285331e0a019c31c8c270a8e0d6442b907115e9151e20f8b81025e427a27cc5d507a61664782897e839b16642bb8541179617145ec83d315be0ecc3ee8bd08313046401f85d50b3215dc2a0834f1e0a) (ReplayFast.packedGroup 6 0x47c2bb834f02ca06042c5837f0f5202cc18986630f261e5c07287850dce07cc323429382ca1f120fec11f08ba15042b3816503fa16c42d98e6709d60a4c0b48844852711a4149864889d70d341a8811f08ba15042b3816503fa12041f6808d0b6216cc73386430f061e2c72586e109d6200c4249003212a204a275c11f0aee1224223c663061a0c4c2c5880c85270b9417787f883fb047c32185770f921f143d2848908d20bbc2c586490f521e0c1898f9283f719dc3ba41e983d207ec718861d1b6d07ee30c86271b8107a66df8e3f0c4238ba08fc29303f60c6c08f81e903fa12cc255834f069a057409584470a520f0a0fdc293023e07a42758624823f0a4c0fe81fb0526047c0b287e6823f1cc439a831b023e057239ac4bd0cee4152398c7e702d21eba38bc2f51e9507ee31d81fb0c491c1601781dc8d5b0d3c1a68dd91be60e1c70845eb805e0b6c167822703b913ae275869083fb07f4149c4b909663ab42c941fd83fa0a4a247c2f706790a4e1a987e706ba17ac35686ed06ba213442984b909560d34275829310aa15ac247884e8bd70d741a987e70c7617ac376c1650f6107f625984ab069e0d340fe46ad8826103c42946ab872a31ba327c351069a16bc74246438b0e004c3dd4625a096396439846098ac63ed2303c46908ce218a2f5c4811ce1177615783408bab11ac23387b48b871a047da85650bb2120c182802120a5168680485bf0b01166623885e51cd9117623f845c8ab315948294155860a05522a1c5e10a21148e34780ec8a230b9439a44ff8c86358a27cc2eb1cee3da2275c639090639c2274c26f026609a2266cecb092511761a8834d20010d4e24b845d06a60d3c24e85b51e5911761a984b3095614a20f4c47d03d10d4e1a9845388f618e4738435386ba1174229882f02c61ec423e81e906a5123e2a585ea88bb0d3c1a683be86a70d742558351097a0d4c417885502c61ec472c8ffb08fa209c3088851103217bc23086050bc63112229cff1093a3cc4341845306ba12e4255834f097a0d342b583bf10a62154426854b0bda213c2f08db91c5218ac710445386ba12e4255834f097a0d341df849d0d061a1419d885510a6125c23c884f0bda21342b585e10a96384c6c885a91c5107260e48d78883b0b4c19e43f7856a193a1b4c3171e050d761b4841d06ba0fda20ec369072e0e741c28381096612ac1a7852d1bd90fde1a7834d07ee371c1d18dc287ef0e441c58dd087eb20cc1ab883686d30e0425984ab069e0da41fa852d1be90fd61a78369069a37141cc8dea86d30e0425984ab0a5a0d341b443ab836e337a1b4c3691b9e0e1c7014369871a0e0c6ed435d870212cc1fa435b891e0e4c1d4839f1b8d0d661c2839118e50d561ce8c7c868f448c78a411f8c7639c408987bd068e047c3d543478f821f143dc843b090e118c30287b7030239ac39c873b0e6e1e143a487771de2124c2d1862c852712ac25e85ec84c30c8c0af425f88f24062101c3a1219107f629483be83f7125473841e98c7639c20e7c03b210907266c7842b1a3d015602a81888317132c2904189805a01ea0c3c2f71f8103360c380df019a315a0c3ccf5018e317a0c2c2ef0a9a11a43244119868a0cf417c868680cf14dc89e856a805700e4015403388f6114a017c0670066304c0178c69053e06145f182611836189430d8118830b188c3158119983a141c60a40cb884e2e5203bc627214a309a033c0770066019c60a4077805e0edc6fe406780ce00cc5f18af11ca5019e019802f18d20a7c13080670a2a3c1c0178c6900ce142c03b4067806600bc6348067030a3052033c067006600bc60e829f04c2186460d407780663052033c02f053e098408c802f18d2143428385130066019c5e78c0518362ee460a8c19098e409a026cc230c562fa2019c077005e13ac1a6863f0c7a3be43eb802f09d601dc77c8693005e3aec38284eb00ee3bec019804d18d23b0c31d850d0196308c5e88c290ace16a44c686011331032e01784eb00ee3be4634850d1d761c14019804d1d86032c0c581891c2a352485240cb805e13ac03b8ef918d2143475d870500660134761834d00ce18f40b88187068e072482b80ca831700bc27580771df23aec3828033009a3b0c31e8639083a17b40c541c9979a2f245d884ff17b506265be8b79170a06245c4418b981a30e45ec8c450313159c2d484251319061e3128c3917b2159c065c5a9130d00ce03b804d005e31a414f84eb1d860d3416a80cb00660eec1dc8c2d180e308481a903716aa061c1a38d49039230c45c18ebb083a159c0c4818b0a1a30cc212814511f1062e5de8bd305b60b541068c2f0b4207ac51741898c7e18f43eb418780ee00bc01983bb009a30b481b8bd3077230840658c0718d213ac1a680670c7e18f45f381870fae2ef20c3c4ff1d6a30cc2868c2e819700bc1aa903a80ef00bc0658187005e0a7c0c4826100ee2cbc59d8f13039a2cd20c4c077005e31a4275834d0c7e117c16a845905b205c40c4818b165e2cac0608ef70a1e2c9c14c8b3f04ee408a0c5c187031301dc026802f09d60d3431f845f08b205c481b8c0917d23c4c77b818880ef046403b41899c8230b203bc3730c7e00bc1a6863d09d61f5c0178c6900ee061c1b98523166901de0338077030e2ca45938eb51671061e02680e301ae)) (q (ReplayFast.packedGroup 6 0xb462484f50996146c1a5816d0c7218ec1348bc720ee0cb4139829509a21dfc61e86d306ea18042fe86c909462bb42a48722865b02446088395005e2ebc01684f5099618ec19683d70c0a0cfc1bb8eeb1dc90f5e3bf860115310cfe0da851b20ee0e540178baf005a13d4265834b02da18e430285ff06ee1c8437786c91f7a1d740be85490316091c61e85951d5d0cb631c863b15da180c54b42958c7a18e476f42698122304403c863b05120e544bb8603129d081609a807882432f1c150827f12a502460488c2b213601e2048c09118920b5416c8121180608145ca84290e9e2f1c150827f152a0e741cf8c35076a2d02102c121180601e4102839f02522d02102c0130122312430f8c350a1218fc31e82050fb21302102c4db0c36311a0e2c61f189104860488c491f76187c61a409187ca424203cc07917e202446af8c490c3a0484623409197e218e431d8c350c4e2dac2988c4680f3081403c874f182101e6009820502e618fc31e8079186a142c0e284c080f32fc40178baf00f22d040168395099609a45ca80550d4e1b24048817c84d3081414a8b6a840b09cc5f8802f175e01e45a0802d05aa18ec16c8bc705320a5c1f28c1109a21b4c36484d5188e02440be8d39099630d20e2cbf1005e2ebc03c82cf05b2136c26e81c5188e3794127894280f32fc403c8205005e0b3c31c82d90242311c1348efd1295048631e8639024108160178baf0c7a18e4123824f2252311a090c4db0bd9032649f82a9128101e65f88079012300bc5d78639048e093c2b88c4680f330d409080790a3a304427a802f175e132c0488bdd0c7208147ad8c0300720e1c0be86cd0d921b3c3ad8eed0a4203241e785951f4630f2102cc3517e2189c623412182422f1c615909117e2405c1f8418f802605cc31f863d07220e1461a8c030a161374260412198562fc41968b950242304414d820482430b5416c818f052e3f245ca818f18562fc4624842902410cb66158bf1065a0f941f8432d97e202445ee8c2b031e0b3c16a833f05b6304425583d7188608340f5829b065a2842255cc2b17e20fc63118c4885370e2c60f41bd894a1832048cbf101220a6c61a8b6b0026307c31f863d07e22f1c0b980691a6a14542608b61037a310c27184f10b3a328c60143f187e218ac61543f1805e2ebc265851d1822018c62183d78a1a3c7214dc01301222fc431f863d059e18e416c829b178e1f6416b8c490a0e130426d81c5213a311a16bc2d505b217e4773429b80d216f40de4091983e2fc422f82d508b20b6416b809118060e5c1c18c2b182201d428e852b172a0a6c6248c3d07d609e41e989508123307c16b804107ae30ac1c5809118210f5e26e8bf1005e2ebc16782d505b21bec7ad812b1a82099c39e8b950536312413c893e85af30d41c683a3182230ac28e8b6a837b30f460f802f175e0b6c22f82cf08b20fc45b081e307ae06f44e640ef81de39d41648150859b0b5c166826687db129c27183ec891f18e431d868887b340f48a2858087ab0f541ec8cd107a633121ecc3d707b2373a1eace0519be0f546ee44398c0210e2229c5e11c6d111e2f0846f03f1103e3478f7487eb08741898f82877f12247d0437f862e089c748435d9c76356c0f58d9886a713347d343518cee19b21a7c319091d0d367d38ecb1f8d097e23481ff8e0610ec7b741f388d206167b7818483570bdc3b74181805e2e8c5ce84191755047e017800303722f3a057c2db0e09004e009902a81330e341d38c6c80433a1c7c7401383561f9c04c847d1ce2126c0d587e7013211f41678153005e0b6c08f8013004216e42d881dd04be02aa04cc1ab0fce026423c811f04be16c424d4099823e06ac3f380af0d0a07f40d587e70302047c057868503e612ac25c8573013107f618c877c8303047c0d587e7015e1a147f340af83561f9c0098021030220cc3d780a9012a02bc4248353096612f41a68445107618341fa8601199102be2c3811e8133004c01080af0fbe1e8404c87cc83e71f7c3f785510f9906060d587e703020d4c0b187b5088a101c3d8418183561f9c1a984ab097a0d3422981630f6a11140c085ed0f6e1ec41ab8dd4835707cc0ff81ab02d220dc0d5837f06a212240fe883b086a124a0d5c11f0b160dfc1a8848903e615dc0d585d51cb2103c33187990e02124c219835d0dda0c640ae811f069e0d341df8447078216d422ec665068906ae2bb81f306fe0d4408f84890b860bdc30383191cb2057422e811f069e0d3421981ab077e111c2da834288bb124c3a28e4b0cc6103e189831110110fd61fa882e86ff07cc205837f02d220ca1bfc1f3023e0dfc1a7834d081e0bdc18c815d088e123c1a185b502520f0a223c11f069e0d342db871d0785103e20581f302ca1ed21bfc40b081e21321a8c11f0c861fca0fec11f0aee1d14725844683e707cc1e7811f0b2a0d3c1a8834d03fa193c2408e8507da16c46ec8df31c221ab427a8293206a000a0fec11f08ba05940fe4293899200e467441fd8f8a11a408f86430f9212240f9834f069a07f42a085670b6216bc3d286ad05de1ec432483bf0f1a10cc7b641fd8f6e07cc08f84ab097a0d341f7911f02d21ebc11682f506320cf43dc85ed0302425c21a8e0683e7047c1a8834d08ba07f41f58e85023e190c0f981650f9107ce23182930912) (ReplayFast.packedGroup 6 0x304a033c06705aa057c16a8eb305120572033c69305aa26ac0ae40399a46305459a838f180d00de5e98bcf071a2f32015c091042200ac01c808f00ce02bc01b8d23123d02be01780c104b202bc0018b2501ae2d12057c1b7015e2d42060c21101aa038c08f40678056023c03c8067018203f408fc02f164a06e459b40fd842201e4047802b00ce030407180d5823e305a060c373042200bc01b80d500062cc401680c10e45035601b82110072019c2d480d507f6171449340d5806e084401c80e301aa2c7c10882db05aa082c8168b2681ab004c07e863f0c7a3c3c273820e81831b1c72a80d5177205cc06084e70301035602b876a80cf084401c863f0c7a18e427182590ada15cc2d88265006e019c59880d516a1019e10882db05aa0834033802f164e2e5c5e08555168d019e017806702422c9406a8b44824306dc057c0e31639019e48f8917074e07ac59c4037806e305201cc02f05b60b3c0ed8259015d00de0718b348057023c01580e5182900ae01b8079005e18fc31c802b00062fd401c84d700ce3064278859f024205b435782930eb60f3c364857302fa13847c28c1a82db341431e86390bbe3b7c60d4121805e000c5fa8039036a1c8c364875b02421aba033cbf5005e000c31f86390c7616c40488b310742019c0da84a719ca444c1e781e7183634a43898e550e3205b2033c3a10b6200bc00180390c7e18e431d8e9d0e460f3c36380670ad639540f384e10e32060660d816d8c32066a015c091002601e401b816d073216a431f845f0c7a18ec0c080e300562ce42d88ba121ae2cec10481cd07fd00ae0178b250072132431f863909e21abc149875b079e3a9c364802b208605f40da857309c2179459d41818302038c5934181873216a410882db05aa25cc2d8820d125e07ac0718b3882db05b4048c2d50cc900de108808f005e0b6c16781dd006e2e745fd81b9123e02442528bf905aa3414080815c81232fe431e8639030202442694181805e2e745fd81b905b6084416781dd123d02466828fdf0c32300201bc45908be0fac047802f012200dc2768181031e07140018c1b0196177c68241c58026063c2d28211005e18fc31e83d307322b7c065884b0b8a2eac260850d0c322eb20c7c013005e0b6c10882cf03ba18fc31e8ba5182a06e41e985a7139a27643fd83830b8a3d7c26041818026116422f83eb005e0b6c10882cf03ba18fc31e84ef098206045d28c1503720f4c3fd418182e613cc27b818f17720f4c4254037811e024422c845f07d600bc16d8211059e07740c0803709e613dc0c7819b07a627340dc8bad05162e5a0cdcc1d05162ee20c7c3990b2e34120c0c02f05b6084416781dd011e0b545d28c1503720f4c2d389cd13b20e0c2e28547180d00de01b839902432fbc1d08135166100de2d284cf005e032c00183d3005e18e467480371ece2dd2065c5a5099e00e40dc8362812300bc31c8c17174e30b42d4803909ae0e6404880cb0f221d6c36480dd851e05f2065c4f309ee00241458bbe8123004c616802f0c7e18f42768c39012213bc27b84c102e62efa048c02f174e135c01c87910eb63a9c364802b0bca05f2047c2d5011e0dbc0ae408f80f204843b3850908be11640488fbb0a5e3e947a683eb0b82023c5e88bcf17aa2f2c5ec83d3072e106456e408f85b60b5410685090a5a130c01782cf03ba116422f8fbb07d60dcc047840101663d3c06e80cb16d206045dc40cb831e30dc0658bfd07a624820c7c181177e2ed45a383970b3506060f5892f088624ca06ecc1301ba2d4a047c2db05aa083401782cf03ba063c0cd808f0302304c1cd8b3283030e7c1cb8b30811f247c0c081b9011e2efa0c0c02f172e06040f58a20833700bc16d82cf03ba2ce46128c1901960e9448f40919fbe0b6416a80750542142401782db059e3eec6958fa51e9a14b47c481dd098607140488ba9172e2e9c5d68b8b173a2eac0f584fd0a66017c1a4819a8123116422f83eb05b20b54150863b01222ee45e28bbf176a06e41e989dd0c0626da048c205012209fc0728c1c81232e4c0488b90840b24ac48d81eb0195071622c845f07d60b6416a82a1005e18e45d88bcf17aa2e645eb8bdb17962e345ec816f09fa14cc1e98039069209fc2e48aa30d6e17841b0418f97ea05b60718b2c824301e4135852e819700bc5d481b9186d02460f581b9122d01e60b68091182201e414a80cb186a0244608816d031e137431d8d41189204845ca842b1321063e6018383183d01e60658c35038a01e2090c12b16820e3c60f407980f2024460880cb186a05b41028c4904d2048461582d505b2180c4a982a10a16325409a8de482432e5462482d505b2063c090426982da02446088269052b0a6c6154269825a01e2102c0cb186a02446088079038a3124212842b185604b45ca41c58c7a18ec283860c82db18ec4b7816d178e404c78b897682db004c0658c35038a310c282896f012230440178baf0c7e18f431c863b0fb225d44bb8f4d0982311c26184dd180605b436984d104e6182c30b8c48838b02442bb869282db00e475386c90056179c0be40cb82da30ac0e28091182205b4615839100f218ec1458bc70c2209cc14680cb0efd05b603c816d05aa18ec832416d81223044624820516820e540b6908f172905b60488c11040a2d041ca802f175e))))) (q (q (q (ReplayFast.packedGroup 6 0x16c465b420d9cfa0bdc1268011003e029c25d84ad04ca15b4163820d0b621172106c0e502e603646538175041a335c0f5880f02ca1e9a126c011003e029c12c824d04cb03640728cd484b312ec256856d1cc2093e342885e849b004400f80a71962036c6c2421382ea05dc17a82dc841f20842f1887a84170c6417c8e7c84130bd4008817502e2007c11690410a49081618080aa83df044c89841d9897612b405283010ad614920ebc7c30a9a1e8a0e6c011004611f408841c58f46025c3d941ad8c720c1473e419b8022007c0538e39015506663fa85e31001065e3e885e30fd9065640d85e710b106462f0881c831f1f2c049879e8317025c04a88aa83131c0437b418186b231b20bec015001602a20bdcd091a02109c683416f864e1d5c03683c91ce905b6170856082af084c77941538bca07e202dc05b0ca5051617b847d1d9a054409cd15301c63f6a090c3192291047e33e831b0ca503fe23d865300b6194202bc58f0b1a015a07ec27904ea354a074cd2104ee3462071c0810086004a06ec15f0592054a068c47b060a0544766901d02be0574040801280b71434754853700b5032e0ab81388183184c670860c8027004c72740bd802606b205cc01318b902be00990dc8037004c00d409180264342047c01308e901ee00990e480f3004c82b407780264282036c013017901a600980b880cf004c6ac405f80263c8202ec0130ca9016e0098ece80af004c260402580260092016c4f700ae00b402d819900f6132c07486a680b7015c0168f4880631a1c07640079c461a92000c001000e00c416a815d005e0b3c31c863b05b2049c0c182670ae22cf2026d12b204900e623781d6806300c400380010c7a18ec3a68b168063001c01c80af0062001c000802f007218ec31c8079059e0b5416c8b171cde016c0268d9680b736ec1338f36809b1654026862b16662f440718c12809b2c5c0178be517362f245958bb317be132c35884f700ae411406581e717d6199c0264031800e0004017803900f200c402e85950b7e16e4026805f17ca2e6c5958bb317c6429402d902f01ae36ec5b1875b16962f7c75386c9008610fa02fc04d08be116403b862b1b76304c5fb83eb01a1017603c86390c761a1c22c849680630004017803080b713dc0c587591dd23954265805b030206645f5827704ea01746208b9307ca302a018c2cf05b2099c4a1805f006100e6000802f059e18e416c80392122048c133857080bf18e42b84039800239bc0034037806e00e44d4854b136100e62a8854d14d500de53689b30a9e2a0a003c00700f234ac03c8001000e0b54167833d08be424401b848f00ea16d41fe403785aa0b3c19e80fe806300bc0188b9b175609445ba40319e02093c1298b7a805713642dd856c800f00bc5d2800117ce001c59a802d00562ef402b8031007200dc6198f1f0da61b2426a8c31182a0e6c07e8bf8806f18f416a863b05b20f9428982970c1d00c6000800700562ef45f382d505b20b5c619803107ca2e3c14b8d3280630004003802b177a00bc5d28b3500ae00b47a98c0680571d3c0178ba5166a00b45f38639180e016401c807b0d4e1b2426a8c3100562fe426b80dc805700bc31e82cf0c720b646dd84e704ce17ba003c001182a00bc5d28be7059e0b5422c82d92122048c0958267170605446108497049a124453088c920da05141f28b55186601a45de829904ee292a000c079005e18ec015816d0002132c26280c1173240cc5d34001800201e40158067011e00dc090816d000e00c402b8273005e017c036875d1ea202440c48bac812318ec308406d89ee18e431d85210b2a1a2419d8ca480bf0484003863b023d00c60708bb8800f00040b6812100f2023c0158067006e00bc31c863b000e2f5c5d48bc1067613dc02b81991caa1a243ac85950315001e000816d024200ac03c802f0c7218ec278803100ae06640038e551732000c3ac833b0b3a40bc34485bf174d00c60338bb901c20002003c4f1033239543ac86390c76062c2ca859d20722f3a000c013012205b40908079011e00ac0338037054600bc3198b2916622c9c59c8b2516360cec0b784f70b3a132c0c580630eb61d645978ea70d9239543b28181163e01c4018808d010205ec003800100be05f43918b2305ce06d41f28b3f031e06540f6819103ce08cc2df8051166e12d4878806d008e2cb20c8c6330c762a64544865b0afa0cbc7de87090b961bfa0c7c2e7000e05bc0c8827d0476063c845857e831f14d42998ec482f700bc59284f703161d6472a819904e63f2459f8f5716460cec22c8f33025a125a018c02f164a18fc22f84590c722c74018817b0e462cdc0da85bf07da15b20c0c1ef00b6065a0b6c08f00562f4c60a80790676060407f4121811e048460a816d030304d40708b3482db30546108397074a41b45fc8781166904860158079024205b45e783a317a105b619d80fe824304d409080fd02da0e9c1cc8b2c82db364c59841219a46083c1d385fa81fb18f431c8c4e806f03f45e98bcf024200dc1d383a307322ca45e88bcb1fbe3d6c784412181fa2f4c0178b99176213dc5e7863d0aa62f3409084d11caa1d64156818b17b6168c30c8bd503b22f62090c0fd0c7a18ec1398e8d17b6047e301897681fb0cec2dc848e818300bc26584c7175502be7d483a70752) (q (ReplayFast.packedGroup 6 0xb2484b872f0fb2065c6cf8db3073236a20aac12702ba0c1c39787d50fc213e43e840c588fa004400f8151040a1dc203fc023042201fc43d80c5108205a40b188710f7e3fec72c8821105609d418484f910d50316011807f10f612fc0aa8871018a1efc72c882b10da3ddc08f887d1e321e4c3c285450692083a062c07f004621ec0aa8871018a3c6c07b8ffb10d6208423785e31e8e1e243998e6d10d905560b287bf05ee0c64436886b1cfa10d420a84591a7e397c07b803910410316011807f10f60b7c175820d104101fe03f80230fd901fe03f818f018a008c0ca81630f3e0c040aa8688832b063c0628023097612b4756880b032a0c04052856b1062078c2a58473011a1b5c0aa8846832b0314756880b00fe063c0d287ad05e207440e987ad08ee3964418854b012a1b5c0ca884683a712d400c8f3104ca0a1a0e8c211097612d40bb85770b2608047be863b02aa20c40e881d31f6d065625a84bf20c501fe0628211032a069413487ad05e23ab403f8577046d01fe058807f046f3df442f8830832b008c062818f097612b418080a50ad60654076816901da20c42a58c3d051239f20cac4ad097615ac7fd826b08fa054425684bf0bde08dc2a5881b032a0aac7cc8dbe846f12b425f823684d720c42a584ad097e20d42f68452846f17bc0cb8e3683ab0aac1728daf1db60b04749418f846e031601180c506723ab413582f50022007c17b80a705e612b425d856d03aa063c07641d5895a12fc42f85ef038a33bc675854d0331063e25d84b50b2612b42b6818f1c6a059413e40c59d5a08c418c8e7d000212ec25a8ead052e164c0da87f10f9e15ec0628c3703aa2d6406d8c18818b0a641c0845f0a963a745fe83fd183213ec062434985e608320cdc2fd0216066c7f1433f855614420f1c17502e20c040f1432d88fe1602195c64d1f450bb625b856e85b711a42f187790e050b6618286ca85af0acc30842c583be0a7c1f742ad81ee051a14dc0f90b31080e1c98358835b0e6410140d1835a0342017c02f17550a660178ba884930bb4124422185ce0b1205ec07901790826110914e83d70c0c2ad405b8cee016c1a840ff8cea03fa0ecc02303d61f2c0b981750422076410482c905ea0c047c88298852b0a9c1494209852a08243e7429584220a542928541055a20444058169101e396423e8ffb100e054440280f70bc60a6a156c21102ea3ac214dc32b0c8a1e2436c8254852b14942b3817502e2449c0ed41d983d61f2c10881d905361f3c0ec82948537407c14cc269101507ae3e581eb04321f520f5c21105ea149414c80e5063205cc10880bb068616c460c81eb17710a6610e87e8852f05d40bb863b06360b72145c639228d082614585eb02e60dfc10485b1030d0a560f38173002205d40b8837f05160bd41b485eb0002076c7918381079e0f9c1fd817302e20a543938b971d3a2ed214acb9f1d3a2fca149c23b2261084e222849683af111424e40bb842600aa054c2a90dbd008e01181d71ff20a4a011c293060a120c00f8581004643e42ac40238526120c18285810a82008c05480bb107a06b4144c84108260c8c193828881770a4c0d68307004605a4191831f064e3fe440f880f105221e41708219054a08ec77987090c0602ea12ac2a504760952149c023015206960d2816920190a2e18b82128513211c4058841037312241fa4111860a120c2d04023803e11ec011830502223dcc33f86a920a504461448329004606b425d84b502e612fc7fd827f03723964191860f0b260a2c3e887e10fa61f3c3f885e502210a3e72c82b68517160c1194289804606b4144867f0d0619d47fd827f102e20d42f28847097612d425f8e5906462094307859300fe3a3a144c023201209fe25684bf1ff617ca139c60119e1071613981c480ff2104405857b108d008e7f3868300463d1423d801100323ab411a8497088a01fc163420b85c21b7a054c6390415008e008801f014e02a42b48639004612fc1e48f0b082e0f7a13ec7a70f7e15ec3e3427984d2205a13bc679209509d615582a9102909ce04980950ff509ae25a84bf1cb2184c825426982c61e7a132c44500a1096633c9046849b11bc2f0843707a106e633a900882ab18ec1938e7c81fb120c0aa40e9837203f40748d1a81fb09fc07e8d4c8373359c07e8d208223180c1ae40d5834e3bba015c319095a12fc088863b0c720b3c12685ef0f9603541a186870b2a065c00083810c7212ec0b9817117562f0c5ec81b703722d6c61c8e6100560f3c1f38c3117fe13dc14940d582220b3c1a187cb049a12b425f81110c7217bc25d86850ada099412c887b01aa169c0cb8bd884cb12b425f86390bde065c61c4259895a12fc31c85ef02e215341078bab03722f62126c111059e18e4106c2b510ed04460ba817702220be416e41d7895a12fc2f9418f82ca075a088c111031e08341798197095a12fc0b885ef0f96366c0dc8d4a841b0d0c0c7c11102ea05dc0c782dc8323178c0c8418f866e0bdc179817302ee1e7c3e887ed0f9615343f487730cf61f943f88e7909121e0c7258f1520921f4a088ce7d05ee004400f80a7041a04440c78cb0822339f417b8011003e029c25d84ad0ada39840c78171194239f417b82f3095a004401184bf058e09341438ef9195604442fa8c9d1966107c129881c849b) (ReplayFast.packedGroup 6 0x73c791427984b20812104c20912c20b940b188b7061609ae72c88d705520b04197420984f208147fd8689068608cc135827710be08221a1c205005711f419a83010056054400a817084f3081419c823304d63fec72c8279032a082619f8343033a08242398afa8687063c4ea433f93f2299c39689ac84d73fec50b8acf14aa27142f181a72222036c2b88d868453178c2f08a70840b08141948ead04510816756833f040a058c4818a3504d62c240858e5914f21db4555426b93ca1cb4135433f82d2081213bc30d04ed09e6185827886730c9c031833586021982114c2050452262a16ac7071e821ca2135c01315f108a60b2888f059e09ac87080131cb208a44ea840b05a908a617782290aa21cb45158a391ed62822114caef15fa08a454e42d593be27a44dd8489069909ae18c826b0d0e08c4755426b86323e0434b811b04d6028474f426b85ee0c6431d826b00c611a40848fcb011a0b545158a23134211042f0871b08961baa16ac33515f6275457782d5034e192a19ac72d12450c867438f68840b2b3450b816511c60c844e2872d040902e6240863b01710c86566816511c6089e5668a3b1cb2042c5468a55018a0a9c56882db064e17e40ea40f58136115403c801b01e908160098aba829f089c1fb40bf817e2422009c14f0902004c0ad820501b90b7e16f8097012a228a16fc9d5012623ba167c319059e018a16ac54b0a9a2752167c109013e3f2a121c63d04850b06385908111f108361068fd6806b02cc01a42998cfa217a14bc57b0513152c206821d0e8216ac15e82b91ca109fe1908679213109f675f86950ee109e61848a0884ef0c2c51c42759df20012060d07b018109ae209840b22922bea134c21f121d099649a821512450986193863905f20d4433b9055010e1404825419d8bc60cfa039cfe9033a01cc3b0425586460926130815d023600b211bd0c71fc6020400d41fb863607ea085d0c71cbe3f8c08584550136006c0ae82d101ea01e2114cf471d0e3e9a107c47f0ad20d7a106c00f082d02f618c8639017a016c0af420b8ce61642102c09d0035023e2b2802908fe14ec1e48f0b0b9e139c0518067011e3f5c1bd8286830f1a140c34201a0d20fec1f141f189ce38920f1ce7304a9077618281e32022077407e40a1813a02840114013816e004a0f1c04b1b763e7416c41dda07a0b620eccfdb06323a647fa80bb02b9075632986710b0e1a420e9c11300ed07460a781cd8632018a077c32301dd07167fa8e99203a02740b841a59f023a647fa80bb0ead066e23d86830931066633f8fcc832f1d5c1fd8e56832b053c1938062832311ec33f8498831f178c15584730a2105de1b58e25001627aa0bac51f1d16095a0b9ce99203a3fd404d8171820a01e20b7c47b0d11058623e83010d7e02ec0a8415584323bca0a2c1131f0104e634281d682431a143be4117888a3caa07fc54105b102be19080ae81df00b40b040e380e20de202ac0410776340a003c503000e0152062c4691ec23e9a009c3c9090200bc06282d5059e05740098150818b03bc23040bd85ee048202dc3050451004618d82f908fe004402d40bb8022038a02bc01100ad02e6008816e815f004407f40a7802204e2048c0110289004e0088012811f004405e407f802202e203dc0111d8101e600880ae8037004400d407780220242036c011011d01a6008807a80cf004403c4063802201da02ec011214500be008806c805b0044034402b8022019a012c01100b9008e0088024803f004429b850d03e100663ff90468023008c00f802b022e006400f87d504d200ac008819b1cb209fc3978197056e3592015c01f0faa0064008817502e206d401187ed04d2029418080c503ba03dc2a08ffb03b2065c0ea87d0803f006400884bb096a00ac0da82f50e2e1fc418c80bb06861a140ec901f0fd2164c3e7857b17ad00663f2885b0fca0044015831905ea0cf400c815d02ca1e7c0928d3e8033116473e4011804612b40b984bf00fe0064008833b0b820ce419985b91cfa00041c088770bea065c5f68c31183600bc5e18c3f005a132c0318b3b181a0ecc737401180320c640ae801102ca1e7c18c82f70a3239f422c812502a1004603f8019004608b425d84b5095a004425f801f02aa1ff47bc885f02ee029c0e282f3033217b4677415582aa3f343f24155803201fc87087f100fe00641168011003e029c011822b02ee05543e74177863239f422c849b0fc90556108833505e61e7c0d3809302aa05dc411881f10be06446d8881a82ef069c1898637049233020aac46308ee126c43a40f988d23dbc7b4401990b61f9403f80230032210c07c867910fe09a41088e591ff6208c13a820b10dd03e6011801910863f341344019804612d42568011003212fc0bb8171003e03e47fd82690f5a05540c784450bda3f5c416805109d20bec05387f70126331c66c83831999063e07c807f1ff609a40aa849d0cf23cc40118269108e1eb425a84ad097e20c489380951cb2209430785ed0c0633b20aac5e1106903e625684bf004617bc0cb8155092e11e423e81cd224e09a413c87ad106a20c407c8095193d0556011807f032e396425a84bf0866184c13b8155102e209441c8847054e122c1a3415584d2396425684bf004617bc03f8211002211f424b84451fae126c2e0815502a2))) (q (q (ReplayFast.packedGroup 6 0x32146d0839118f1096e12d8c8287a3012c1b643cf929208ec4aa426184c21d5a174c29b0d420ba2022c30509063f1402243c185620f021e6c6011e7a42ea1b1c31f216d090e3ab8327209602c4837836283973a647fc83051f6a40240e582430aba17ca103c30d040d0f0618f90b8875f1a3c1d742e985d244da125c24b0d820a6a1ddc6d50e210ece171854f20061b7438582ab20990ebe7da8ec720110e068a9811306ff122c3008fb11d423d1a1bdc48b0c023ff47d841c5882a07121bbc57119b100860108e88809b0c3402642bda18a3e3a15dc30b033900d615482570f361c3c3cb86e70f2a1bcc301904d057a0aec877803505050a5e1fc906882a711b40a940c388e6152c14b80c30dad082e291820b01d90dd6071840083933744701839f190905ee0e4817b083634742148d7483030f2c1ad818086df0f1c28483c086d3104c55042db8c0a0b6a166c44f08610abe1578e968387070c16643638a1a0302090c5db024100a631c8483203a00a47fa42738d02184413943619d5a22c21acc44103190d4e24484cd0cb90d362a88b1885af0c4c31b868c83830bc416b40ab862202aa0b8c2230381037608481708093012406e434b875e1e021a1c46b08ce22ca19fca911f1e26d210fc54f043d055e1718156843f085c2d5418d89120d4a07ec9ef0a9627c206ec0dd1436088c4cf40dd843a08544e4408b82be0b4c04580dc8093089410c821f134901160c68049008a03f201ec03f00790c9612e8e1c807b00f416690da862f0c542ee42ed8c42189c70b42df878a0f0426e83e085af0bac46542c5894a39fa150ced303bd07860f084e503b50a66209840b144d09d61d4839d18dd09a617d8e6884cb144c28383c48493089410c89388373104c0dc42278826102c479420f81460b12106c61d1c35082e0d286908413280c15389f4840b3cfc52d85e114a507ae11e82a0838b178421141a9a01606b43558dc281370c3418983cc8117115c04540238136008a0c9cac115723da4528417583261e42090d00905b21594347405f85a61a5c02f40ff845a4352077c41301f102ae3018f291f4d027e05a801d0d0601e602b83611315019e25482ec80af02d4241801d0c720c6469f901d0053344402e401d80ce007472c80b5005211ec7a28ead0156084c0d4823300ae184404f8163120a23ac05f8078813f18445678229156e01e62088d88803b02d4033802900f2069474c830508f618e47a281c500b641fc00e9121010a1184109841709623dc4202402980ce02d404f8f7308f618e410980ab005215a41e486e90b9e1184273820c81573ab416f847b01de058c48288ef116e10347fb8e590426242446b80ab11d503be75682df08f62b3c55d8a17081a3fdc72c821315a22a3455b80ab8af605d204fc1730169020e87a86e880af0f2423d863908c219d482580b103d6174c2c7805701e6105c6798d2d001e3ce203cc32301a101b600b805080cf02d403c8067159a0d640e280b51ff229e45848ff5020a0c1480e8e990c723c9407f8a350646092403680ef13ca02ac5558125024e087c04182a505ba174404f40ff9e4a3fe453c8b091fea0414241901d1d3218e410c8e5902e201dc5558085024a049c1528053013f044427f406780f202d40b4816511c6019c05a8ac508ca082c56886371576102c7fc8a551d3202347fa8105203a120c31c81731cb23ab4031817100ee27145468121142e0c1c04282e70476069c02980ff07b501a61e485cf00d1019e2b182d90c120c1423f835f07921ba42e784e700ce0f6413a828680f302d41028acd16260d647fa8e99203a041458481a5162a01e44f281c515f244041b14023813e008a102c0b502d2059456788e3040a3ab450b4205958a3fd408281a515a2407474c8079138a44040e28aba80f3026c03c41c1812e153c0e041878146083a05ac98f040a084411380b50412099418b82690ee60c940c382b305ae0d7406c80df049e19940568c5484d3081405a836884532b443018a8c8413248c10f896083530d0c19f412184d20d3205ac227040a08441b782f50e2e1dbc14c835d01b2037c18b812105ea19bc0a781a90e2e1dbc3088fdb22a6199405a8c550036028c1048229192d0a66113820506de0a641a5436f9d5a08144b082191269089e10282271d5a09921b4c92304462632113c22713150d8e7568a34844f089c1b0c165111d0d764a9860313210d2e49a821d1319089e167822706960d660b4816312050d364d0821913890d2e566816511c5089e756822684930c8c19a82488693046c0ae4227840a089c10c81691469089e1028269044e27121a1c21f04462b3a19fc9c5044a279a16fc2df142e089451b42df8432087456742998d0a07f2102c205131d09ae25486b4840b3ab410242099da21aca102c205041209ac23c8f65040a09ac23c82090632454c34b8299023609e400083c908c2105c160c4b11ee20a1a13cc4451e6109ae13c820504121a141358143063207f47f580ad05be08a42b88cee84f3263410282091fb602cc135814304f2264449a829712f509e68a983190cfa047c7f990550b9a08a424e90970256436417a80ad05be09de66c80e118a509ae10282090122223a104cead12c2058c4b082e50412081413c827704d609dc7fd8013058200ac0ce833e858311bc2398aee839f) (ReplayFast.packedGroup 6 0x6400e83e7016a027c477890908160be4077401982d200340d880190366396418c848702ba044c205816683670c6447b8e5902ba0f6c4694019886a0d2446f840b1cb200620c4c43b054e181424981890505063621d82da830b0a941034167886a124c3a287371cd60516300860511b900467cd8708801b0d0c006844908d611946d388c511420d6413085d911f224040e58ead028a088472c88d4801b0594006801111f20d64243826111fe10ec450816721c223f20b3c413030900460068e5907ce004489990e106860f8c00e835505b60dca008cf810226396400880b502ae3ab400281671ed21e0c39b8e6b082618144ab4167882624420abc4870686124c3a287371cd607cc07c860511b500467c08113068600441f1801d090e0d543028e6b0e7e1cec37c87490e22124c20988e4801b0034480835911f210ec45088f9063212241a188c51d5a39640ae88b511aa044c78c860b0f261e5416b873b059903a647c843b11f2091475688b4801b03a41f3800d1cb2176405a831902ae3ab4002815d0226180473587390e761e143ca8f6906b6236a0abc5d9068622ac0b388ce801b03a4006809f016a242448282f9082603be764818d11ad003672c8487001a3ab400280ef02ae3da43c18e4b077e3c6445741579222091445e40ef867e03bc48a400d81d20c641a1863908fe0be475681cd079239d4230800d036503a600e834901d239640ab43e382d223021b9c16911cd055e1aa8f190c161e4c3ca87850e761a6c73581131d5a00147b48373117a055c473437382ba0b2487c85db06630a9c31840e9882a10d41a48489091a3ab472c823300920d5478c860b0f2a1cec735842d02260dcc0ad815d050e3dc47598e8d01d20cc46ce42db854e0b6a1c0c23b07010f7e2f282a70799059e484891511ba179c153860505b1055e3c9879b0f0a1c3c7b4816711b60a940ab43cb886a03e21c0c2a705d10d6e4838f191229059e454816713950d660b2816911c10066243801906ab05a4633434982ca05a44744343848e0c5a19fc16512250ce60b288a0862f3ab400242d98ef20902167c413122503f607e89dc80b3016438f8fe4857f04ac7c042038c0225620c0c3cb03020d6c1018354850b0e3c6fa426b8906014c16c4245890e104c26690ae83a30bcc18b40bb817604f20e5c46b08ca23f20dcc43b0169051623583388033133478c4005828a05a400281b9028a05a400289f5059e05a40a28005003206e60b288ac803305a40a2800513ea27e44fb899d0032280430081b9039627fc177838083970bdc18c85d90d02120c0e5907d0a3218443b08129019506e60b48145000a27d41fa801985ee0c641a4899d13f218ec72c8f81010e098487089f305ba27fc4fe860501e209142a6826b001100161428019000a042c0e8400582ca0c647f5809f0372001445f83431166102c21d82be83730c641f840198032042c0dc40198032287c0b2833f116100660dc848d0032042c1ef433988ca22d215fc18d1cb222ba142ce4d03a3059444141b982ca22c20a2c1b9028a074419c83f283a306e40a2816903a20b3c1f941d194ba295480a8285014a10bc0528a5114a6102c21a84931cb21d148618a46837305140b481b907c607441428261016a05940f9c4871132232c466843b082607ca0e8c1b9028a05a40d282bf03a20d621f1c14503720f8c0b490e105090f8e0dc814502d2069487082bf94b6269c396801314a106e60a282bf07da0fd40dc82f9063205140e68e59001a003c1fb816507c50fde31c83c908fe11840d9c3f705ba06cc25b841687ef175c12241b982ca06e21fac48d089a02f434343ed828a0fb41f9c16511090fb615f831905ee0fb47fa868121b204940ae43ed828a004c1ac43718252454a1acc91912961cb44a241b99132233c46681b911950bee04a809313510afe0a2816914ba0afc5288467081639645298359148d0afe009828481730bdc38a80b8850b059446041c384da0dc46b440878eae0c9c83780871c8641a20a2c2bf064e12340a282fb07e60ad472c8e810eae398c08581c284d31e0c36a82848387073403f817f2126070c1338ef520f21384834826907f20fb21f9c14502d205940858886828b0afc193814507e33a047f5867b0461051615f816907e6059424683df003a239447083f1090e104c7e387450e6e18140a28fb087bf0c9c7fc82fd1cb20f7a1f9c019057d0fb6242823e8453180411442bf82d2059415f8005112a001418c8feb013e121c85d87950e76057408983ec800b0c647f5848d1ff239347f1810b0d0e3f6c7a78004857f0afc44343f19cb2234215fcff91c9a0fc456d8ac31596102c15f80b487e3042c19fc4891cb23fe4726890d091a1a2c7f1801d1476184419f8601092603840678c9b1e9e33fa19fc7450e8e392c3c28f19067e2a2a1f6cfff11190fae2f0888c87d303dc22341b98a9a06e21f1c8c308ce233c46588c7087618041f1424d855209321a9c43b0c020d4a1f3c43b088223e21f1c57b08120d4a1dfc3bf12ae3c64482406988fe01a487c424d8c0a09321f0c03b1e710f7e0ea8691222a090a1edc1130c163c6476b8e6a87b339341f48fe282b318ec19380b120961d5c0ac8f8087af08ec1878e9507e5096e13a825a82b3021c0ac427587ae09d40e443d7872e0e8c1d28c7287a7)) (q (ReplayFast.packedGroup 6 0x40740598105013a029413c80a100360714022823300920774690806f00e201946988d751aa635fc0038c64818f1a242b882051c7d02ce72c86110122072c7fa802b0466012402d80b182b633dc09180c718c900460628259018a02c410c80131f021d5c0b0811b0226069472c802f02121dc40468011156626fc1d98aa281633e043ab81610166044c0d280911cb22a444e5830f04760a9c30282e7042a069c14186f10dea1b743738f3b0aee02c433c8ad902e2065456040ed80262af2062c0c501da001419482e1048e39640478ea502aa1c243868e4b0d3603c42458e7a81e300147c38b0e81db00141708329048e39640d28f81155e3a9408986050e2203a6379870d02a90376002820a818b031400280dd132a005400980051fea03dc182848320fa1d5487480e906321a043b08125068103a60028ad7158e054c55e40dd800a06948708ad4818b0014076900f018a00a401840c5800a39640d28f81155e044c187823b054e18141418b0d0daa1ddc0744011802203e2055c00512a9023e0028ab08117363c0998d668047284c0a98a1480330014076400d82420f32002c16902ca3ab400c800d0156037418c82f50c8202d40118005011e08b43b7833d0c220514045849101ca03846c7813518c9023e0478005018a03c420988fc81e311a432080b502ce0012062c641016a03c47b484130f06396472580f4811f00141238641016a121c23481ff001a008c062808f0ace08b410781cc81eb3c644ab40199d5a02ac06e8641016a008c0028e5911c20c8400c40ab81ba224c055800d01ea03fe34080fe81eb2ab405580dd01ea01a446f40f5803a03d406e84890046119c20584930e8a392c72c8018815702ac06e8892815703d40a681851d5a00340a48489044e02ac45d890511e642ec21d8467099902ae00283191cb2057408980ab115e235c0b988d2830b07640a641738af6119c1a9414d81ba2394006814d02e60d820a6c467029a237a0b9c0f50af60074209835281ff061415a80fe81eb03d4011889482b30be43b7408f80460b3a034c08f21ee3374034414d804612342074149830e073207ac0f506323f6c0ae80b700360cd400640f580462b6c0b9800c8047008c18b40f1890e0f2a06ec0150019008e0b4802301ba00742438f810226396463383590c0a3ec42c280e881bb0694011800d01ba007400a80231cb205a40c68c6681bb00340118165002a0dca045c46902cd008e7568005004619dc18d82f9048e0d44825850d1cc607ec7c0875702b20a340788699051605242e34023801a005487080051cb202d4243802302ca104c12f889280470594488818d12ad005607a810501ba022c00a802281eb0cd403182d10602053407a81508117042408280dd005e022a0c2c77d045a0b4c0c240bf828a02fa0f1c21d0446245a0e5c6010c0a2a4a0e2c01b02b5026e04d8a1f061e2a4a0ddc437087106e632c8228836711bc0e240f985c203e20d8c48b1ffd064e2198274831300144fd40078712001a0c2c3032169059e24381fe82af055c43981bb10d1055e6a383ab1b1902ee05d813e8297078c07cc3090b1103be2a68b06818b102c47b40ab854e08ec05540bd82260eea006c00d017a06947c08e590226004c0628057090e0c5c75680f901de3fbc3c6870110ba06e4205849281f3121c42e8a3115ea2aa4205823b061e0622077c18d1535031600680bd00263e0408987570166396419381a50c760d0c7568005010e15c402b8487086a031407782f721c20b7407890690aee052c07c82db12ae10241b4414b886a121c232814b0816124c3a2874b0dca1cdc34e8e6b02ae18144df4157842a3cec10f830f12ad052e5518b030c0a104c06640ef886a121c232848d03aa17e473587390e761e143a4849302d2102c0c940c5886a121c0028113064e18ec1a180c505ee438416e80f101de0a6407c40ef945228342058605019b179470b40c5800a0c9c24681d50bf239ac39c87851ed205a450e40bd801a0334756800501de02f442e814b0912055c18c80571cb205740898167018a102c0ff40c5818a2a6a0b3c2951551055e0068057019a03bc75680bd0296055c00283431cb2059c4e189b90be208640c2416782d22ae43968ac882af05a450a414b9622278c57b872d1465033600680cd01de3ab405e8057000a10d472c814b0816055c7b487831c963c6485d8a0482af28a41ef8aa2829710d42448465092603e43a28e4b1e3242ec50641119e321e5434d80e8817b0034077805b1d320c14241907f010a3fd4082901d0c720d0c24680bd00ee014c135814b075e40242d88e82819b03bc0068057090e10d47568005019a39640888f6901f21e24205869b01d22a92088c487160e2ad420580e91f563f1a066c00d01de015c75684350c723fd4241901d1d32016c182810520fe021405e8077024e048c02980cd022208ca077c013001903a62f28330803323a478c88d0801b059475680e90672006400688ed116a0d64396826111fd03a60b28ead000a00647c081131cb200340d883e701d2098405a848701de102c870815681df23d407c90e1044d03a67c081131cb200741aa8605090e39ac39f873b0df21d24388891d0925006600680ad00320ce40b281b111da24041ac809701d223e447e8ead116a1cb447f8e5904e500660b2800d0362) (ReplayFast.packedGroup 6 0xd40b188ca800b00141e7414d800a2c020a5c00520d5052600289a2828b00145474133800a2aba091c00515c104860028aa6822f0014586410f800a2c3a085c00515cd04260028acc820b001456a40fb800a2af207cc005135d03d60028a5681e3001453e40ed800a26f2074c00513ad037600289c681a300144f040cd800a24da063c0051249031600289948183001445240bd800a23c205cc00511f502ce0028996816300144be40a9800a264a052c00512e102860028afe813b0014574409b800a2baa048c00514c1022e00289d08103020489f4087810e220404b888a810f024c04a8920810b0b240d14073800a28640b188b880e301ac028406f800a197a033c67d09390176450824d1135015e0028984809300144484045806e0c9412e8db30c4638b201bc5db0e4a097470f86291b6900d600380568057096c0c9802b03920e6c6ed402b874e14fa010c00512c5004e00989890bc6251a009c5e10bca252a008c00512aa265c15e897c800f3ab400340098d220062003c0090122001c0048ffb002227d40098a01004227fc02689f6804300440048ffb000e27d40cc89fd044a00ac01b4011801202440048ffb000e39640098021002208641728035009a1b7c1548a48806b29dc1268a4e8023008400380090026396423e8ffb0136297474480110f26269c3c286fd00cd008601080070012004c10c8e591ff600d401b8a87149a17dc05440378012396400380130c223fec7fa8199203a041411980370c0200bc058403794ee293c21b86050552022a01ac02b001100c610d80348043002472c800700263fec52e8a5b148e3fd40cc901d020a294c52c82570f2a1cec0e981b08027396423e8ffb0c7606947c08757064e0964395801502360124119805d0026045c0138109094e00dc0cb87711a9e35ec7a780470a0631840118d7080230c040a883e914a50036862864680130014003800d03120bf47fc8fe31c9a28f45128a2d1cb2282c302824d14320c6415a8fdb00c6042c1ec90cb13463bd40fb855120f20022006c005000e3964006801121d200a4726810b12fa265c0108924805300144a44011801a001c7c08757064e004487080291d0208dc1184029a1c200540184011800a0c9c3ab8f81001a190400882fd1c9a3f8c11b8f4f1e6a021c0ea810f0182390c46c85070a26090c87d8691212e446c0c08970802300140068007002a26bc396801314d100360028007001a0c640088ff913290046002802914fd00360038e59008a18440478011001a3fe434582191b3a0054117400d800a00445258a8114fe3a9410c820714e60b8c21b800d135d011600280071cb218ec0d28f810eae0c9c53f8aaf046e0bf4302808705ba08e41f88005034a29fc7c08757046e27b4187811300220aa417180e9050500e60028ac68063001432089af052229f40d3872d222211445344011800a2b547fc8a56800f00c401c80110122396400380451e5610cc5198a15140e122c2f182ab068d00c600880070bce005412386410ae200c42378039012239647b487890d3601bc1b2890b033901be50182090c6100c60488e591f021d5c3958259023608cc0248013022e00bc0cb827d004e04243b88f4f006100e60038011008a00e40378013061608640b6818f15ed01be0038039043211bc15d4039800e00440228e590122026c00a803900cf02440098acb1386008455c4039802239640488007008a072c3088015082a001412386410ae2179c0a1816b0d8a3a9c009811704fa379c01c80599b32039470b40398bce11f404882331e56126c21985bf0b82385c01c80091c5a03ec72e40458122396432082470eae0c9c3958259002a08cc0248013022e018c0cb802702121dc47a780470ae2178c018cc631aa235f46b9850300470e2402c4011800a001c0088a2d08de179c72c8a0b002a1814153843705b2268a008c005000e190412380110652008c3458e590c22023c75282b71b81008e0088007000a08647c081130652091c72c8ea5064e0c2c175864102aa1c2436a801303aa17e4388818f153d00460028007004600441758641048e050c018857105223964308808f1c7e05ac3618e55008a170419d80731c5a36f46ad849f132e0dfc4c24045869e36641b880df192d00c60028ad7002a0c4c4e3802101d9008e0028011000e091c72c8f8121c22a3c0898ea5061e08ec30282830daa1ddc0028fb3158d004600280070c8200c400280070c82091c31d8e591f020c9c08d80dd01720bdc0088015010e2c0425382dd038e18140044011800a2a7c39680151379001e00880911cb2001c0118a0d143a01145208259148a122c0dd8a30808b181417082a5061208940b6832f148a1c2405e8f80804700440488e59000e03440d28ff503320c1c07b8023008a05b42458225037628ba022c2e11466290c50785e5044a052a011c247142a287c501820914361794245862f0a3e008c13c8a10802300140038a3d203a069451f848b145a06ec0e68a18800f004c003821902da031400880451cb2184455a8b070c0a091c08b8aed080e15c40668b10808b004c7fa810503323a64182863908fa00ac02d907f02b60214230826b00ce105a003c011018a11f40488e59048e001c0cc8adb15220a9c24b8433040a0f32003c0c51cb2024400881cb0c22091c0638ff51d32)))) (q (q (ReplayFast.packedGroup 6 0xb6178863501aa1c1a008c4470366178423782b90e663e32003c007056a1a1417990d8800f004401380070169004600880dd002200b4013801100de1cb405e4011818e009c05a816d03ce017c2ca90f301360f04008401b816e006a04dce5900d1026607e89dc812f0634015c02b078e008a048c4b11b59022e297802e80ff11ec013407389c63bea01bc3c50222008a017c3c30132008a013ce59004e05b2016cead00e5009e7fc816503ce1904034859500fe08c48734025812e08f4083810d06c600b43aa40238046059c4ad400d8bc20032011ce590046029401b894f004e047c2fc8025048e42741538035111202d424e838108663f5457240278046253c11d82a7014a25dc7ec915303de02d2011c0a5006e00d444483191fb239648a98fdb1fd602d4089811b14be298c2b8909d06f611c421b841512ee15147138ed5032e1e2415f8eb31c021ccc0178c991aba140c21080270045022632082f91d9201a201bce59129e00dc3418677013600d40858f190f2607d4444808901220a6c0914089806e1a0c002868100bf06048734037806a222472c80370d0a1654034847705e219ec04d894f021600342f08122806f39644a780b5006e027433e915315da044c78c87950e7606c45724037816a39644a7803511120bc423b808b0cfa454c4bb8113062200341bd816b139e3dec15a82f30bb6454c08d867d0632060c7ed8001212614bc00d805f006e022416e8495047d05ae01a88891d120dec3c987850e0e2b8a045c03511120bc4054808b0a9a1c1c3c580930dc23ee40b6408b800a022a051c5690606028c1af416782c600d4444414f812a23b404989d281471ba405180c2800b01fc00a8167009200a404f80051cb219dc7c080ab018a044c30282a7031e0c3c0b640059d5a0334059807f00523964002831302ce027c0558f190f2a1bcc305831902ba044c153828281ff3ab40c440fb81f6037c0708d8881f731940728c8880ff053c1e0905900fe059c04f90e702da03ec11680a9215e02ca03fc0ab002a439c0b6830f0eae059c33b822d0152084404f82b505ea181402480c5028218d417880ff039a01fc0bf909304ce176c11c85450f061e2c37f869d03da16b414480a5016201f405181c281ff00540b38677018a01240b6830f1f02044c3ab82b505ea073403f817f2126099c2ed823904d2151207dc14f078200540b380fb0cee1e4c3c28049018a3d0c02b40fb811e439c0b380b30666027c24587950e76015c8568fb08173178405c409785e60aba034c0c5015201a404b80ff015203140348097002a059204bc16b00520694340816d0286031c17c80b1012e02ac05680490282436418c82610546023c3088b5d215a0f5a06ec0fb01b906160df8f0d0db505ae0c2868102d506167fc816480d302a4062803500d103ee0b18030817b03ec0b180bc81d302540d180e88303396c0b64111822206140c0818718f506b625481bc835311e418e41a5806a05920d1c097012602f207ec1b501f9067e796849a833b09dc06d82c2812b025404b803083330854063419592b606544ae895f08860d5c6858886832b25744af8357088633120c9c1db225e02120c7c0ab005200143518e78831b14a41b7852e830f06141c68c8c830b04440c083a3071631f20c0c3a7074a0a12088c3d31b420ea41c98dec813304440d481ad013105d61ae8605040505be1de8d2a822b0b7c7964111835204441cd838318f90446639838f1b8d030e7ce836b1eb20cb2060c4570935028608880a1018603c47fd80c111e5044605080c301e23fec4798163157d030e0618e591541030e57d803511e60e0457940c181420ad47f982f3160a454c86c81130d062bec581837b15e501861868e890f2a1cec0d8843709161054300842d00c21a6c3c981f503f23f4c210862d0552045427a838702e902be0238d4280bb06e40e58ad0809b12740b78496806300c402e88ab1142396444d8111114500c6756804d112e030c02e88ab030222741868899018218e417f867f114e00c444d831f20c202bc837815e8187030406188a908f6126c06040c3830a229c02e88ab0182217c75680c3113d06160c2804d9152013445041859e8a0302026c181113a0174455804d1145030e06188968303030444c805d1156228c2459153022618040c3889b03a21a14453818500ba22ac7d08180830f017445588a30c02122c8a981131e3206163ca873b1f6222820c0cead112d0176060805d03023fcc44c418191460604060805d004a22a408f85f9114211bc7d98ee10e0506061538e591135017644e80c100ba3fdc454405d9146396402e417388ee3c6400687930bb61aec156826c8287050c0b8c035009105b675680cc82d70c647f5408388f2020c7db416988f21ba207ec18b012623da077c0fd02d2153c0774169869a2c120b3c1fd00310596010816182c601220aac8d91e99054e16590c082a311dc23780b8815f18e417f9061063e02bc23d84b7095e14e429e860d07621184029841703d6005c0cf40f181e2054c54181511fb229620a9c0351196054c0b18a5882a705540788035038229d48a9867d14f6044c0a9415581e200d44658a7502a2296418c915314f6044c0aa9097068a0d0410882f506f617844d88a85227227f40d3885f1b6229aa0aac49d01e1054e1bf8a8482a3) (q (ReplayFast.packedGroup 6 0x66c00241219e8a001208fc11f0009046642f8004822f3c6c002403380660012087cff7000904263688004820b15e400240ff9d72001207cc67f000903d633c800481db1a1400240e98d060012068c67d0009033624e8004818f125c00240bf892a001205cc47d000902b623d8004815311e4002408f9e620012046c08d011e32240c38c90811f068c0c48e0e811b378c63a80b71bad01260858167191100e67db8004805b1114002402989360012013cd251bc610ac6e34025862a39243b74019858a3eba004cd89017a35d2002c1a5000a00940048e5921c2023c30880fa801306940028025001a438472c831900c6023c308803b1959001601a8027000a031c004802702b200a2004c027003200a433b8005001202b4074800d018e02e2014c027000a002405680e9001a129c0a680c719610026013802d007200241598315005100260248027000a002400c80ed02420234125809e807301240138009003208ec153831902ba027c08982e92262043a016c049004e00140048019015219dc72c8ead013e033401680a9026602fc076402d828208ec1c0830f022e00b40684029804e00140638118804f39640ab8145001200d4024803907020422004c0270c8200240b0802702ae02a407a800501f200d402480bf01fd009e0ab8029004e04140b0c005018e439a0abc03502c10546712802e82470544091405782ae0f5402b414b82fe041c02f8c6c8187010406140c5829603120b2c2b3000d035e6408df3016e052c6fd8d03008e035c667415f8a0a0a1a046c08d01263a7c024415182a2017c0c78d8282a335ac0528d6e824735b46c581871b01001e00387728143062c0c680a0818b03146ec40fd85923d52011c0231b9e31bc0918dc28047054401180fd1bd5054663c80d51905015e02b89c08297052c05e810d18ed052e64081891b9905260158177006d03ae075903081bf00bc01b826301be425a0a3cdab18d604346d14061910e224c4468895111e0fac237806082873ab411a40f181e2377c7058189191d03c60788dd902fe31da078c05f0046322a06fcebb1c4a1a542738d94818f001c0c040c5991603f46f940bf8126069c10b82d4817318440478cb4816b236402240b3807632f2058cc75017a31fa055cdd71be203f4644409b81361e1c69e409b8aea34ec1ff40898a3a0222006cead013602ac00684450256056c8a9815d05920b4c03cc211121632f468990b2801b01e404d8ff1013601e40c880b51cb23ab40068219125624ec12680b0801b026c03c8191016a396401a8ead110e259c4a682f104b225a400680b192be086449940ab816602ac72c8035212e0c6419380b0816701e404d8e59006a02cc33c8685016102ce24e809a8163184406f80e500ba3222055c09b00f208443b98e59006a0964308805d01f501e60558ead049201e2055cead0156078c49c8215124d02ae04d915302263f6405a83190422439c72c80351d5a0bd438b833d054602ac4948883127624f40d8892a8157087407889570526266204dcead013600140a5409b9d5a026c10a80cc81373ab40cc814880bb01740b180be81131d3c14e405782c600d40184007804a093c00340258112015c01282eb0c6a05b41168211018e069c72c8171015605040498184811305b411680c7034e015c01282eb0c6a39640b880ab028211dc0498f0d0d721e0c0a382530481009601a8029063243cc15a8057045a04a40b680070bb208447f585bf018e02240bc809b056a012401280b3015605cc05a409b81260122044c089011a036c1f78ec30005022609481a7037e1b8404481510f1604a432385db04da3b0c1f7908302bd0226370878b0dc61a7c07b8151028e02e432340578b2a026a003c0b102da08b40038211018e015c0d38089018a17846d840898b2a1a0404440b1863208b40038035012a02b43428fd903ae06347f5801306ed001e0588007045624c2003c22d1ef202b434290e11e8a050c00380b50ae20594189819302f62bd48968a648327024c17d912d13b505ee1258a6d0bc233ba0b2c09915ee092c53741439ef2222a097c50f020104a617882ef006100861b88020819f0b4c0c9407f8cf2075a034c10b01ba375201fce09019e33ea010c035025e04d40948021007e01a203cc965043a24b201fc12f026a04a4010815d06460b4c164804100fa00fc01d8f3100fe01e40ca407f846a08bc846849c80f304bc09a812900420574191815b003a00ec01f807d0082396418382d305920b440328f8103b620fc147826f0c2201e403f849680f3176c151849708c62364028851102f62622034c15d05a2125c22d8076804339640948069056e0a8c01080ab06120592034c129000a0ad40638029028601240498079018a01a42ca8223003219dc19d808f0ec218441f08cb480f301240558f8100f202cc0d8c3112259059601380c5065205948288e5f0296118c2a1805680470e7c01141a38742008a0c7c39d0045063620380228317104401141898736008a0c3c399004505fe1d2802282d710f40114167872a008a091c393004504461c88022821b0e3c011410b871a008a083c38b004503f61c4802281bb0e1c01140d5870a008a05ec383004502de1d38022814b0e8c0114011886e004204cc18b01310036237800c813b0edc32b406f89ba0f4202fc3970045) (ReplayFast.packedGroup 6 0xec002800f1a8a01ba007c03700820db4273800f008900ee01c803b008232f42ba403b800a00e401b815f1f3d00e60028033811e05da017c02b09423692011c005019a017c3b38170803f0014047801f007600d40be80810135007e0178023006e007c0664023804602bc01b402f806a023c0be805106f21294027802b010200ec04d40278c4218ac671400f835a055c83c400981b6034c6444005805a003c036802d001e00cc0608039004e05dc004802f000a029201cc66b0b0e144c140402f805a05dc004805b005d00ce007802d004e05dc00480ed01ea016c036802f83060232013c00f005a00040048109023203b402d801f079202a40058169011a155c2af807a801f002401680270152042408c800f050e03b401785b106be016c0238031035a3f5a013c009005a009c04e803301da03d402d818300b900ce004802d004e02740624027801200b40178e2503e23afc0138033016e02aa019c0e101b63142013c009004e3c446424027801200b40198167190e1864013803c806700240168def0c32035c013c0770061007e3b38042801300d40168001006602fc0048039001200cc0958035005a007c0398dfd0aea0a1c04185b901fa057200fc0330012014c00f80f5026a001c095802d001e007402d8026803f02fc07a802d000214740d68efb07921ba400f828680a700cc07a8183001200cc07a8135000e016c6d580531eb6015402c4053805a04d400380f500b600d400080bf0072003c083403980d61e1c1a580751d6e3efc2b383e0801300cc07a8121026a001c01680090072014c03883b511b2016c6d5805985da383a029c069005a016c024816f020d012602d800d1b1100e601980f50305002601980f5030600b401980f5024204d4003801d025600d401c805b00d200240b780278092042c05e80268093372c0c38df8801300240728d7e80130394004403980d201c404483b511b2016406d815b010232ea019c039006604d4003812b006a01240ad80290152020402d80db19e1012601c8182806700cc01cc0390a3a19aa01cc58702b100ce0608121026a001c098802d023201a4019803911b21da4038815500b6041a01cc26d1a5e344c1ff4033823201a40908135000e0074095802d0ae2060c01983b503d100ce0d7820d0065003e08c8767050d002e01c83dd1f3a003c00584b080870f241ba8286806737a470080bd1c31004e72c8012806301247078c91021a37e2009c0310066004c02183c903e1010e0188dfd024e04b41368033002604ac1e480c102ee389483c805302ea010c02480f90142383a029c2970ead00ce018812b015a02a405f81771c4a07c425484a501be184c8258042802700040298031000204b4093812b1bfa09b40098033021e18440ba811d0236118425881470092032471682511a1d004e09680311bfa049c13680b30256004c0ce40b3816600c2021c01302ea010a059c0471fae12a407980b31d7d00c60958030816700040b04031805e04bc1f29069006102c6308808c8157042c06d8c4c807b02c401e80ab021a324a058ce111be6059c64540ab821600f2052c61102ea023203bc0f5035901be037813e80eb00e40b4406d86f2002c00b807500ed00e601c8161008e3f5c25484a500da105a034c3b902050196016813a8093012463f80b71be1017605580b1031204346e540439bfe0124716403d9bf602dc6404003807a000c077804301d20b142978101025600bc27181a10ad5010e01e800301de04ac3a9808b0ea604ac080807507ca0b14046810f00b500f607a85bb000603bc0958753005e0f94018c08d1cb205d2001c0ef000616ec07a80f90b6216fc3a98043026a00f4018405b806a396402e405980ba379c71681871c2d00c6098813500621d3c28e8d2f053a09b40ba801300b100c6018815b1a2609b4009403d8ae207dc46c803d00e2100a021c0030ea616fc02d8035058e05f40218f230135016e2dd803501ea03b409b805b0562184402e808c80b739640b9403180d200c40c380bd1bed00c66e4810b1bc1000e3a980e701de068405080650a4e129c2b7802f01d21394001815b00b63d3c098827b01b2360c2f48cd3036e00c2032c15b0142039c077852f005e01947f68d13016604d4195826d014a004c034ce0d00d237ba052c0e9028602940ae40d9824603746bb80d91995048e66180d91ad5041e6f88e0f01ba375a073c0ef017e000408382c50a26145c1be8509021e03a4050815b02ba36b418f87530962039c01a805d1c1e349c6ab808d0e8604d46d54107a00a056a077c0ef0a5e03bc3a9802b00be01ac02882c5015a031a077c7530b7616fc0068122819f033c19b8f94819f054c150826f01d20ada052c2c9019d017e02f81648047008c0a58023014a31c405e8c7a81ab180407740a5804604340c48dc480af077c02b405f80be0294088405f81aa041c02f8dc681ab374406a8dec82230594088818f1b8500662dd801882e703b415b40b58a2602d20b2c1651b9e37140858dda82cb05946f580dd1c05059605e81871be900160b2800482d305a40024007800e001203fc07f000904e609c800482e33cbc002416d832200120b0c1a9000905660cf80048107020c00240c181820012026c04d0009055e13f800480cf019c002414d83ae00120a2c2130009050613c80048267))) (q (q (ReplayFast.packedGroup 5 0xe0ad815d05923e040048007000a000c0a0803500220f8434480c301fd00460018f81001205040548007000a028c344400382b6057416480030172005483e4003a0a2056c0ae8f811cb2002400880190006001c02d861101020b4c1648007000a08d403c8085010e32d200cc0ad02890046003800500123e043444009a0a200a472c8f81000e001411a80a9000e0014066802d0c22028402440079d5a001c01680051cb2454c7ed811d023604ac0088009017e000400c8091003e0274009401f800e454c095802d000a022a00cc3c908c20b040794009800a3ab400486148023034408f852f032e41e408c81508013001c0969152800f023c00380cd0666019c0048021000a3ab4031807d00820044050802f00bd00461da86bd02e1001e0478007001200d40408fda800f00240108345013e006400181e5000e39640134007801200841a2809f01a203a401a8007013204a40a7801104e20dfa00cc00900420d14068802300320094308800d003d00960048021068a03a40028e330ae232e47e790290049009e0748005094e0344308800d196a03546584019801200841a2809f01a203a401a8005004e0bd40f2876f00320cac3088044804f001c04c814f025200441bf80f702260192011c00900420d140688035035a003400f808705ea10740f0401f996a32bc3118ca88013009c00f8009056638cc0d5813f01d604f2004c009006e454c013801f00460ad414f8133011e00140928117039a011c066817710ca0d9c2b880ce8047008c013c0090055007e004801f029a00ac19d8023827e012c0e6401f803e023c00481770055007e01b80098012003c0028115018d0026002800f075a019c00481ad012d002600f813f023e396405381750011007e06682b30676047c0ba80fa801f00142974007800e025404988f4800f02544ed4005800a3964007807f0c2200b4006814d0272016c00380db1b1217046d24007800e001409c807f00b61654016816d011e0534007801f00463964308800d197e32d42e0802719cd008e72c8611006a020402d803f00c2058c21b895e803f003c002807f1cb2184409c802d003e02ec02d80ca803f001403f8e590c2200b4047814d0272007c163400f800a053403f8e590c2200b404781390042003c00fc5c1006a00b402d80cb039e00260048cdb18a9003e308805b01f5001e0028139003900160038005003e03340078021006e1704163400f800a001c0118021001d008e06680e30ece0412007c005006600aa003c007000a003c00f802302da00740b58039005602d4038403981fe0ed428480f10a5a000c2e084df00ad008e011800f8072) (ReplayFast.packedGroup 3 0x4c05481970292040c00b40098002380c0b58008800b0014050400d800a0132001c00d00fa000c12a80108033001416f40178a36044200ac0050a51004e00080c68023001411a4009800e0072001c0090002001c00280c7000602a4050807d00361d5c02640098002004401080088023003c03e83b5000200140b880c7015a033400386890cd2018a005c001011d00266c08d830c563582000c001005a00142978012800300b4002852f0002004401680071cb23e0402d861100610006008802d000e00040bb8e59032e016c0584001805a001c000801100160584004808d0402016a008c12b0005002682780171fb9)) (q (ReplayFast.packedGroup 1 0x1d5c7568011002a073c163400d8002001c0064009800e0014001800d0eae41a41fd8018800b003c0038001000a0024006400580160012004c0090002) (ReplayFast.packedGroup 0 0x72c8001000e003400280090006099483c8007006a002c00080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25433 : (runProg 6 (evenMask 217) (s25433,get4 s25433 0) p25433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h64 h76 h79 h80 h84 h103 h104 h106 h107 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25433 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4362,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1183,Z5520,Z1183,Z1183⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6564,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u60 Z3005 60),(R Z7795 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5073 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,Z5646,Z1382,Z1382⟩,⟨(R u109 Z2364 109),(R Z6855 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3305⟩,⟨⟨(R Z483 u12 12),(R Z5177 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1534 93),Z5809,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),Z7176,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3591⟩,⟨⟨Z927,(R (R Z5388 u20 20) u84 84),Z927,Z927⟩,⟨Z1818,Z6208,Z1818,Z1818⟩,⟨(R Z2810 u39 39),(R Z7660 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1216,(R Z5544 u106 106),Z1216,Z1216⟩,⟨Z2157,Z6632,Z2157,Z2157⟩,⟨(R u60 Z3061 60),Z7824,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z291,(R Z5095 u106 106),Z291,Z291⟩,⟨Z1412,Z5676,Z1412,Z1412⟩,⟨(R u49 Z2497 49),Z6947,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3339⟩,⟨⟨(R u79 Z550 79),(R (R Z5318 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1592 93),Z5964,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2651 u20 20),Z7341,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3644⟩,⟨⟨(R Z986 u84 84),(R Z5425 u107 107),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1834,(R Z6372 u104 104),Z1834,Z1834⟩,⟨Z2850,(R Z7697 u104 104),Z2850,Z2850⟩,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z5582,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2254 60),Z6696,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3158⟩,⟨⟨(R u8 Z354 8),Z5116,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1473 29),Z5723,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2521 113),(R Z6991 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5341 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),(R Z6028 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2734,(R Z7543 u104 104),Z2734,Z2734⟩,Z3733⟩,⟨⟨Z1119,Z5455,Z1119,Z1119⟩,⟨(R Z1866 u104 104),Z6436,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2884,(R Z7732 u64 64),Z2884,Z2884⟩,Z4176⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4608,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,Z5612,Z1348,Z1348⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6824,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5141 u106 106),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u29 Z1501 29),(R Z5769 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2553 113),Z7019,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R (R Z5367 u20 20) u84 84) u107 107),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1737,(R Z6100 u64 64),Z1737,Z1737⟩,⟨Z2773,(R Z7635 u104 104),Z2773,Z2773⟩,Z3813⟩,⟨⟨Z1145,(R Z5489 u106 106),Z1145,Z1145⟩,⟨Z1960,Z6500,Z1960,Z1960⟩,⟨(R u60 Z2958 60),Z7756,(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R (R Z4286 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,(R Z5526 u107 107),Z1193,Z1193⟩,⟨Z2044,Z6584,Z2044,Z2044⟩,⟨Z3015,(R Z7801 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5078 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,Z5653,Z1394,Z1394⟩,⟨(R u45 Z2385 45),(R Z6861 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u76 Z496 76),(R Z5182 u107 107),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1554 29),(R (R Z5838 u106 106) u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2604 113),Z7231,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3614⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5401 u20 20) u84 84) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1822,Z6228,Z1822,Z1822⟩,⟨Z2822,(R Z7665 u104 104),Z2822,Z2822⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4494,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1231,Z5557,Z1231,Z1231⟩,⟨Z2199,Z6648,Z2199,Z2199⟩,⟨(R u60 Z3068 60),Z7834,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z295 u72 72),Z5100,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u60 Z1420 60),(R Z5691 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2508 113),Z6971,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨(R u76 Z599 76),(R (R Z5327 u20 20) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨(R (R Z2676 u84 84) u124 124),Z7390,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3672⟩,⟨⟨(R u93 Z1070 93),Z5434,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,Z6388,Z1838,Z1838⟩,⟨Z2859,(R Z7709 u104 104),Z2859,Z2859⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4552,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1309,(R Z5591 u106 106),Z1309,Z1309⟩,⟨(R u45 Z2301 45),(R Z6712 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u8 Z359 8),Z5122,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 Z1484 93),(R Z5736 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),Z6999,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨Z714,(R (R Z5347 u20 20) u84 84),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6056,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2743,Z7559,Z2743,Z2743⟩,Z3760⟩,⟨⟨Z1128,Z5460,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6452,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2895 49),Z7738,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4654 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z5620,Z1355,Z1355⟩,⟨(R u45 Z2332 45),(R Z6831 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3246⟩,⟨⟨(R u1 Z408 1),Z5147,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),Z5781,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),Z7029,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5372 u20 20) u84 84),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1759 u106 106),(R Z6140 u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2780,(R Z7642 u64 64),Z2780,Z2780⟩,Z3824⟩,⟨⟨Z1154,(R Z5498 u107 107),Z1154,Z1154⟩,⟨Z1970,Z6516,Z1970,Z1970⟩,⟨Z2979,(R Z7767 u64 64),Z2979,Z2979⟩,(R (R Z4298 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4414,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,Z5532,Z1201,Z1201⟩,⟨(R u8 Z2049 8),(R Z6600 u64 64),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z3048 u107 107) u124 124),(R (R Z7807 u64 64) u104 104),(R (R Z3048 u107 107) u124 124),(R (R Z3048 u107 107) u124 124)⟩⟩,⟨⟨Z257,(R (R Z5083 u20 20) u84 84),Z257,Z257⟩,⟨Z1402,Z5661,Z1402,Z1402⟩,⟨(R u16 Z2453 16),Z6872,(R u16 Z2453 16),(R u16 Z2453 16)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z510 u106 106),Z5188,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1566 29),(R Z5852 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),Z7285,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩,⟨⟨Z953,(R (R (R Z5407 u20 20) u84 84) u107 107),Z953,Z953⟩,⟨Z1826,Z6276,Z1826,Z1826⟩,⟨(R u103 Z2833 103),Z7679,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4518,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5570 u106 106),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2212,Z6664,Z2212,Z2212⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7842 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z299 u72 72),Z5104,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u76 Z1442 76),Z5701,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2512 113),Z6977,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩,⟨⟨(R u76 Z606 76),(R (R Z5331 u20 20) u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1639,(R Z6000 u104 104),Z1639,Z1639⟩,⟨(R (R Z2680 u84 84) u124 124),Z7510,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3708⟩,⟨⟨(R u93 Z1083 93),Z5439,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z6404,Z1852,Z1852⟩,⟨Z2868,Z7716,Z2868,Z2868⟩,Z4152⟩⟩,⟨⟨⟨Z88,(R Z4568 u107 107),Z88,Z88⟩,⟨Z1323,Z5599,Z1323,Z1323⟩,⟨(R u45 Z2310 45),Z6725,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3206⟩,⟨⟨(R u8 Z363 8),Z5127,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1489 93),(R Z5742 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2529 49),(R Z7009 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5354 u20 20) u84 84),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6072 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2754,Z7575,Z2754,Z2754⟩,Z3765⟩,⟨⟨Z1135,Z5468,Z1135,Z1135⟩,⟨Z1930,Z6468,Z1930,Z1930⟩,⟨(R u113 Z2928 113),(R Z7742 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4262 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4694,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,(R (R Z5632 u106 106) u107 107),Z1359,Z1359⟩,⟨(R u45 Z2336 45),Z6841,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z446 65),Z5160,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1510 29),(R Z5797 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2576 49),(R Z7036 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5377 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1763 u106 106),Z6156,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2784,Z7647,Z2784,Z2784⟩,Z3829⟩,⟨⟨Z1170,Z5508,Z1170,Z1170⟩,⟨(R Z1974 u104 104),(R Z6532 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7774 u104 104),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩,(R (R Z4310 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4432,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1209 8),Z5537,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2150,(R Z6616 u104 104),Z2150,Z2150⟩,⟨(R u60 Z3054 60),(R (R Z7816 u64 64) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z267,Z5089,Z267,Z267⟩,⟨Z1408,Z5671,Z1408,Z1408⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6882 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3328⟩,⟨⟨(R Z536 u12 12),(R (R Z5314 u20 20) u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5871,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2626,Z7320,Z2626,Z2626⟩,Z3637⟩,⟨⟨(R Z960 u20 20),(R (R Z5414 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z6356,Z1830,Z1830⟩,⟨Z2843,Z7685,Z2843,Z2843⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4530 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R Z5576 u107 107),Z1254,Z1254⟩,⟨Z2247,Z6680,Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7848 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z5110,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1468 29),(R Z5718 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2516 113),Z6985,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3451⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5336 u20 20) u84 84),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1647,Z6016,Z1647,Z1647⟩,⟨(R u113 Z2714 113),(R Z7539 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3718⟩,⟨⟨Z1108,(R Z5447 u106 106),Z1108,Z1108⟩,⟨Z1859,(R Z6420 u104 104),Z1859,Z1859⟩,⟨Z2875,Z7724,Z2875,Z2875⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4594 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1337,Z5604,Z1337,Z1337⟩,⟨(R u109 Z2316 109),Z6746,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3211⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z5133,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u93 Z1495 93),Z5748,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),(R Z7013 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z5362 u20 20) u84 84),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1733,Z6088,Z1733,Z1733⟩,⟨Z2764,Z7625,Z2764,Z2764⟩,Z3793⟩,⟨⟨Z1141,Z5477,Z1141,Z1141⟩,⟨Z1943,Z6484,Z1943,Z1943⟩,⟨Z2942,(R (R Z7747 u64 64) u104 104),Z2942,Z2942⟩,(R (R Z4274 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z4706,Z141,Z141⟩,⟨Z1370,(R Z5638 u107 107),Z1370,Z1370⟩,⟨(R u109 Z2357 109),(R Z6848 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3298⟩,⟨⟨Z478,(R (R Z5172 u106 106) u107 107),Z478,Z478⟩,⟨(R u93 Z1530 93),(R Z5802 u107 107),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2586 49),(R Z7150 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3579⟩,⟨⟨Z883,(R (R (R Z5383 u20 20) u84 84) u106 106),Z883,Z883⟩,⟨(R Z1791 u39 39),Z6188,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2791,Z7653,Z2791,Z2791⟩,Z3860⟩,⟨⟨Z1179,(R Z5515 u107 107),Z1179,Z1179⟩,⟨(R u103 Z2019 103),Z6548,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2999,Z7785,Z2999,Z2999⟩,Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4368,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1184,Z5521,Z1184,Z1184⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z6568 u64 64),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u60 Z3006 60),(R Z7797 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5074 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1383,Z5648,Z1383,Z1383⟩,⟨(R u109 Z2365 109),(R Z6856 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3306⟩,⟨⟨(R Z485 u12 12),(R Z5178 u107 107),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1535 93),Z5812,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),(R Z7207 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3594⟩,⟨⟨Z929,(R (R Z5389 u20 20) u84 84),Z929,Z929⟩,⟨Z1819,Z6212,Z1819,Z1819⟩,⟨(R u103 Z2816 103),(R Z7661 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u8 Z1217 8),(R Z5553 u107 107),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2159,Z6636,Z2159,Z2159⟩,⟨(R u60 Z3062 60),Z7825,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z292,(R Z5096 u107 107),Z292,Z292⟩,⟨Z1413,Z5678,Z1413,Z1413⟩,⟨(R u49 Z2505 49),(R Z6951 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3341⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5321 u20 20) u84 84) u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5968,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2660,(R Z7345 u104 104),Z2660,Z2660⟩,Z3647⟩,⟨⟨Z988,Z5426,Z988,Z988⟩,⟨Z1835,Z6376,Z1835,Z1835⟩,⟨Z2852,Z7703,Z2852,Z2852⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),Z5583,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2256 60),(R Z6700 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5118,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u29 Z1474 29),Z5724,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,(R Z6993 u104 104),Z2522,Z2522⟩,Z3469⟩,⟨⟨Z671,(R (R Z5342 u20 20) u84 84),Z671,Z671⟩,⟨(R Z1656 u80 80),Z6036,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2736,(R Z7544 u104 104),Z2736,Z2736⟩,Z3756⟩,⟨⟨Z1122,(R Z5457 u106 106),Z1122,Z1122⟩,⟨(R Z1867 u104 104),Z6440,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2887 u104 104),(R Z7733 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z5615,Z1349,Z1349⟩,⟨Z2329,Z6826,Z2329,Z2329⟩,(R Z3235 u64 64)⟩,⟨⟨(R u8 Z372 8),(R Z5142 u107 107),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1502 29),(R Z5770 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2554 113),Z7020,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3533⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5368 u20 20) u84 84),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1750,Z6128,Z1750,Z1750⟩,⟨Z2774,Z7636,Z2774,Z2774⟩,Z3816⟩,⟨⟨Z1146,(R Z5493 u106 106),Z1146,Z1146⟩,⟨Z1967,(R Z6504 u104 104),Z1967,Z1967⟩,⟨(R u60 Z2959 60),Z7757,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R (R Z4288 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1195,Z5527,Z1195,Z1195⟩,⟨(R u8 Z2045 8),Z6588,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z3018,(R (R Z7802 u64 64) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z5079 u20 20) u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1395,Z5654,Z1395,Z1395⟩,⟨(R u45 Z2394 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u76 Z497 76),Z5183,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1555 29),(R Z5843 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),Z7250,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5403 u20 20) u84 84) u107 107),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1823,Z6240,Z1823,Z1823⟩,⟨(R u103 Z2823 103),Z7667,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4498,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1236,(R (R Z5566 u106 106) u107 107),Z1236,Z1236⟩,⟨Z2209,(R Z6652 u64 64),Z2209,Z2209⟩,⟨(R u60 Z3072 60),Z7835,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z296 u72 72),Z5101,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u60 Z1426 60),(R Z5693 u107 107),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2509 113),Z6972,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3359⟩,⟨⟨(R u76 Z600 76),(R (R Z5328 u20 20) u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u16 Z1620 16),Z5988,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2677 u84 84),(R Z7493 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3675⟩,⟨⟨(R u93 Z1076 93),(R Z5436 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z6392,Z1846,Z1846⟩,⟨(R Z2864 u64 64),(R Z7710 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4554,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1310,Z5593,Z1310,Z1310⟩,⟨(R u45 Z2303 45),Z6719,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3183⟩,⟨⟨(R u8 Z360 8),Z5123,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1485 93),(R Z5737 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),(R Z7001 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩,⟨⟨Z715,(R (R Z5350 u20 20) u84 84),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6060,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2748,(R Z7565 u64 64),Z2748,Z2748⟩,Z3761⟩,⟨⟨Z1131,Z5462,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6456,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2908 49),Z7739,(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R (R Z4254 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4658 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z5621,Z1356,Z1356⟩,⟨(R u45 Z2333 45),Z6837,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u65 Z434 65),(R Z5151 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1507 29),Z5782,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2558 113),(R Z7030 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),(R (R Z5373 u20 20) u84 84),(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨(R Z1760 u106 106),Z6144,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2781,(R Z7644 u104 104),Z2781,Z2781⟩,Z3825⟩,⟨⟨Z1155,Z5499,Z1155,Z1155⟩,⟨(R Z1971 u104 104),Z6520,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2990,(R Z7769 u104 104),Z2990,Z2990⟩,(R (R Z4300 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1203,Z5533,Z1203,Z1203⟩,⟨(R u8 Z2050 8),(R Z6604 u104 104),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7809 u104 104),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z5086 u20 20) u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1404,Z5662,Z1404,Z1404⟩,⟨(R Z2456 u64 64),(R Z6873 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3317⟩,⟨⟨Z512,Z5189,Z512,Z512⟩,⟨(R u29 Z1568 29),(R Z5853 u107 107),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2615 113),(R Z7289 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩,⟨⟨(R Z957 u20 20),(R (R Z5408 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1827,Z6280,Z1827,Z1827⟩,⟨Z2835,Z7680,Z2835,Z2835⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4520,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1251 u72 72),(R Z5571 u106 106),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2242,Z6668,Z2242,Z2242⟩,⟨Z3105,Z7844,Z3105,Z3105⟩⟩,⟨⟨Z300,Z5106,Z300,Z300⟩,⟨(R u76 Z1445 76),Z5703,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2513 113),Z6979,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3418⟩,⟨⟨(R u76 Z607 76),(R (R (R Z5333 u20 20) u84 84) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1641,Z6004,Z1641,Z1641⟩,⟨(R u49 Z2682 49),(R Z7514 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3710⟩,⟨⟨Z1091,Z5441,Z1091,Z1091⟩,⟨Z1853,Z6408,Z1853,Z1853⟩,⟨Z2870,Z7720,Z2870,Z2870⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4576,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R Z5601 u106 106),Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z6728,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3207⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5129,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1490 93),Z5743,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2530 49),(R Z7010 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R Z5357 u20 20) u84 84) u107 107),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6076,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,Z7576,Z2757,Z2757⟩,Z3767⟩,⟨⟨Z1136,(R Z5474 u106 106),Z1136,Z1136⟩,⟨Z1936,Z6472,Z1936,Z1936⟩,⟨(R u113 Z2933 113),(R Z7743 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4266 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4696,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R Z5633 u106 106),Z1360,Z1360⟩,⟨(R u45 Z2337 45),Z6842,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3292⟩,⟨⟨(R u65 Z447 65),Z5161,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),(R Z5798 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2577 49),(R Z7087 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5378 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z6160,Z1765,Z1765⟩,⟨Z2785,Z7649,Z2785,Z2785⟩,Z3830⟩,⟨⟨Z1172,Z5509,Z1172,Z1172⟩,⟨(R Z1976 u104 104),Z6536,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7775 u64 64) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R (R Z4312 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1210,Z5538,Z1210,Z1210⟩,⟨Z2151,(R Z6620 u104 104),Z2151,Z2151⟩,⟨(R u60 Z3055 60),(R (R Z7817 u64 64) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z281,Z5090,Z281,Z281⟩,⟨Z1409,(R Z5673 u106 106),Z1409,Z1409⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6883 u64 64),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3333⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5315 u20 20) u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1583 93),Z5874,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2628,Z7332,Z2628,Z2628⟩,Z3639⟩,⟨⟨Z962,(R (R Z5417 u20 20) u84 84),Z962,Z962⟩,⟨Z1831,Z6360,Z1831,Z1831⟩,⟨Z2844,(R Z7686 u64 64),Z2844,Z2844⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4532 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),Z5577,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2248 60),Z6684,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7849,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u79 Z343 79),Z5111,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1469 29),(R Z5719 u107 107),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2517 113),Z6986,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3452⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5338 u20 20) u84 84),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1650,Z6020,Z1650,Z1650⟩,⟨(R u113 Z2720 113),(R Z7540 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩,⟨⟨Z1111,(R Z5448 u107 107),Z1111,Z1111⟩,⟨Z1860,Z6424,Z1860,Z1860⟩,⟨Z2877,Z7725,Z2877,Z2877⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4596 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1342,Z5606,Z1342,Z1342⟩,⟨(R u109 Z2322 109),(R Z6798 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3229⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5136,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u93 Z1497 93),Z5752,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2550 113),(R Z7014 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3527⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z5363 u20 20) u84 84),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1734,Z6092,Z1734,Z1734⟩,⟨Z2769,Z7630,Z2769,Z2769⟩,Z3794⟩,⟨⟨Z1142,Z5479,Z1142,Z1142⟩,⟨Z1948,Z6488,Z1948,Z1948⟩,⟨Z2946,Z7748,Z2946,Z2946⟩,(R (R Z4276 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4714,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1375,(R Z5639 u107 107),Z1375,Z1375⟩,⟨(R u109 Z2358 109),Z6849,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3299⟩,⟨⟨Z479,(R Z5173 u106 106),Z479,Z479⟩,⟨(R u93 Z1531 93),(R Z5803 u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2587 49),Z7156,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3581⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5384 u20 20) u84 84) u107 107),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1797 103),Z6192,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2796,Z7655,Z2796,Z2796⟩,Z3861⟩,⟨⟨Z1180,Z5516,Z1180,Z1180⟩,⟨(R u103 Z2022 103),Z6552,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3000 60),(R Z7786 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4370,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1186,Z5523,Z1186,Z1186⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6572 u104 104),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3009 60),(R Z7798 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5075 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1386,Z5649,Z1386,Z1386⟩,⟨(R Z2381 u106 106),(R Z6857 u104 104),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3310⟩,⟨⟨(R u76 Z486 76),(R Z5179 u107 107),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1536 93),Z5813,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2602 113),(R Z7219 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3596⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5398 u20 20) u84 84) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1820,Z6216,Z1820,Z1820⟩,⟨(R u103 Z2819 103),(R Z7662 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4470,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),Z5554,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2197,Z6640,Z2197,Z2197⟩,⟨(R u60 Z3066 60),Z7830,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z293,Z5097,Z293,Z293⟩,⟨Z1414,Z5679,Z1414,Z1414⟩,⟨(R u113 Z2506 113),Z6952,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3351⟩,⟨⟨(R u76 Z594 76),(R (R Z5322 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1594 93),Z5976,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2666,Z7356,Z2666,Z2666⟩,Z3649⟩,⟨⟨Z1042,Z5427,Z1042,Z1042⟩,⟨Z1836,Z6380,Z1836,Z1836⟩,⟨Z2853,(R Z7705 u104 104),Z2853,Z2853⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4548,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,Z5586,Z1304,Z1304⟩,⟨(R u76 Z2286 76),Z6704,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u8 Z356 8),(R Z5120 u106 106),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1477 29),(R (R Z5732 u106 106) u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),Z6994,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3470⟩,⟨⟨(R u16 Z682 16),(R (R Z5343 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1657 u80 80),Z6048,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2737,(R (R Z7545 u64 64) u104 104),Z2737,Z2737⟩,Z3758⟩,⟨⟨Z1124,(R Z5458 u107 107),Z1124,Z1124⟩,⟨(R Z1869 u104 104),Z6444,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2889 u104 104),Z7734,(R Z2889 u104 104),(R Z2889 u104 104)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4650 u106 106) u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R Z5618 u106 106),Z1353,Z1353⟩,⟨(R u45 Z2330 45),Z6827,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5144,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R u29 Z1504 29),(R Z5772 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2555 113),Z7024,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z5369 u20 20) u84 84),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1751,Z6132,Z1751,Z1751⟩,⟨Z2775,Z7640,Z2775,Z2775⟩,Z3818⟩,⟨⟨Z1147,(R Z5494 u107 107),Z1147,Z1147⟩,⟨Z1968,Z6508,Z1968,Z1968⟩,⟨(R u60 Z2962 60),Z7761,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4294 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1196,Z5530,Z1196,Z1196⟩,⟨(R u8 Z2046 8),Z6592,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z3046 u107 107) u124 124),(R Z7805 u104 104),(R (R Z3046 u107 107) u124 124),(R (R Z3046 u107 107) u124 124)⟩⟩,⟨⟨Z247,(R (R (R Z5081 u20 20) u84 84) u106 106),Z247,Z247⟩,⟨Z1396,(R Z5657 u107 107),Z1396,Z1396⟩,⟨Z2435,Z6863,Z2435,Z2435⟩,Z3314⟩,⟨⟨(R u76 Z499 76),Z5185,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1557 29),(R Z5845 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2612 113),(R Z7266 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3616⟩,⟨⟨Z934,(R (R (R Z5404 u20 20) u84 84) u107 107),Z934,Z934⟩,⟨Z1824,Z6248,Z1824,Z1824⟩,⟨(R u103 Z2827 103),Z7668,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4514,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1242,(R Z5567 u106 106),Z1242,Z1242⟩,⟨Z2210,Z6656,Z2210,Z2210⟩,⟨(R (R u60 Z3073 60) u64 64),Z7840,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z297 u72 72),Z5102,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5698,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u113 Z2510 113),(R Z6974 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3412⟩,⟨⟨(R u76 Z601 76),(R (R Z5329 u20 20) u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u16 Z1623 16),Z5992,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7504 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3677⟩,⟨⟨(R u93 Z1077 93),(R Z5437 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z6396,Z1847,Z1847⟩,⟨(R Z2865 u64 64),Z7712,(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4556,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z5596,Z1321,Z1321⟩,⟨(R u45 Z2305 45),Z6722,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3195⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5125,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u93 Z1486 93),(R Z5738 u107 107),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),Z7006,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5352 u20 20) u84 84),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6064,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2749,Z7567,Z2749,Z2749⟩,Z3762⟩,⟨⟨Z1133,Z5464,Z1133,Z1133⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6460,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2921 113),(R Z7740 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4256 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4678 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,Z5623,Z1357,Z1357⟩,⟨(R u45 Z2334 45),Z6839,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u65 Z440 65),(R Z5158 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1508 29),Z5788,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2574,Z7034,Z2574,Z2574⟩,Z3570⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5375 u20 20) u84 84) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z6148,Z1761,Z1761⟩,⟨Z2782,Z7645,Z2782,Z2782⟩,Z3826⟩,⟨⟨Z1161,Z5501,Z1161,Z1161⟩,⟨(R Z1972 u104 104),Z6524,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7770 u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩,(R (R Z4306 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4422,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1204 8),(R Z5535 u106 106),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u45 Z2084 45),(R Z6608 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3050 u107 107) u124 124),(R Z7810 u104 104),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z5087 u20 20) u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1406,(R Z5666 u107 107),Z1406,Z1406⟩,⟨Z2473,Z6876,Z2473,Z2473⟩,Z3318⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z5192,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1580 93),(R Z5856 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),(R Z7291 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩,⟨⟨(R Z958 u20 20),(R (R Z5410 u20 20) u84 84),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,(R Z6292 u64 64),Z1828,Z1828⟩,⟨Z2840,(R Z7681 u64 64),Z2840,Z2840⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4526 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5572 u107 107),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2243,(R Z6672 u64 64),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7845 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5108 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u76 Z1451 76),Z5707,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u113 Z2514 113),Z6980,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3422⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5334 u20 20) u84 84) u107 107),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1643,Z6008,Z1643,Z1643⟩,⟨(R u49 Z2694 49),(R Z7523 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3715⟩,⟨⟨Z1095,Z5443,Z1095,Z1095⟩,⟨Z1854,Z6412,Z1854,Z1854⟩,⟨Z2871,Z7721,Z2871,Z2871⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4584,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1330,(R Z5602 u107 107),Z1330,Z1330⟩,⟨(R u109 Z2314 109),Z6729,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3208⟩,⟨⟨(R u8 Z365 8),(R Z5131 u106 106),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1492 93),Z5745,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),(R Z7011 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3503⟩,⟨⟨(R Z722 u77 77),(R (R Z5358 u20 20) u84 84),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨Z2762,(R Z7597 u104 104),Z2762,Z2762⟩,Z3773⟩,⟨⟨Z1137,(R Z5475 u107 107),Z1137,Z1137⟩,⟨Z1937,Z6476,Z1937,Z1937⟩,⟨(R u113 Z2934 113),(R Z7745 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4270 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4702,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1368,(R Z5634 u106 106),Z1368,Z1368⟩,⟨(R u45 Z2338 45),Z6846,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3293⟩,⟨⟨(R Z455 u77 77),Z5163,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1528 93),(R Z5800 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2578 49),Z7111,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5380 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),Z6180,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2786,Z7650,Z2786,Z2786⟩,Z3854⟩,⟨⟨Z1175,Z5510,Z1175,Z1175⟩,⟨(R u103 Z2015 103),(R Z6540 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2997 u106 106),Z7776,(R Z2997 u106 106),(R Z2997 u106 106)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4442 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1211 8),Z5540,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2152,(R Z6624 u104 104),Z2152,Z2152⟩,⟨(R u60 Z3056 60),Z7820,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z282,Z5091,Z282,Z282⟩,⟨Z1410,(R Z5674 u107 107),Z1410,Z1410⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6905,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3335⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5316 u20 20) u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1590 93),Z5956,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2642 60),Z7333,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3641⟩,⟨⟨(R Z983 u84 84),Z5418,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1832,Z6364,Z1832,Z1832⟩,⟨Z2846,(R Z7687 u64 64),Z2846,Z2846⟩,(R (R Z3910 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4534,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),Z5579,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2250 60),(R Z6688 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7851 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z5113,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1470 29),Z5720,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2518 113),Z6989,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3455⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5339 u20 20) u84 84),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1653 u80 80),Z6021,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2726 113),(R Z7541 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3722⟩,⟨⟨Z1114,Z5449,Z1114,Z1114⟩,⟨Z1864,Z6428,Z1864,Z1864⟩,⟨Z2879,Z7730,Z2879,Z2879⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4602,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1343,Z5607,Z1343,Z1343⟩,⟨(R u109 Z2323 109),(R Z6821 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u8 Z369 8),Z5137,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5754 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2551 113),Z7016,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3528⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R Z5364 u20 20) u84 84),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1735,Z6095,Z1735,Z1735⟩,⟨Z2771,(R Z7631 u64 64),Z2771,Z2771⟩,Z3799⟩,⟨⟨Z1143,Z5480,Z1143,Z1143⟩,⟨Z1956,(R Z6492 u64 64),Z1956,Z1956⟩,⟨(R u60 Z2947 60),Z7749,(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R (R Z4277 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4718,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1378,Z5643,Z1378,Z1378⟩,⟨(R u109 Z2359 109),Z6850,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3300⟩,⟨⟨(R Z480 u12 12),(R Z5174 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1532 93),(R Z5806 u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2588 49),Z7165,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3585⟩,⟨⟨(R Z907 u20 20),(R (R Z5385 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1810 103),Z6200,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2802,Z7657,Z2802,Z2802⟩,Z3863⟩,⟨⟨Z1181,Z5517,Z1181,Z1181⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6556,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u60 Z3002 60),Z7789,(R u60 Z3002 60),(R u60 Z3002 60)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4374,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1190,(R Z5525 u106 106),Z1190,Z1190⟩,⟨(R u8 Z2043 8),Z6580,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z3012,(R Z7800 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5077 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1388,Z5652,Z1388,Z1388⟩,⟨(R u45 Z2383 45),(R Z6860 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u76 Z488 76),(R Z5181 u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1553,Z5816,Z1553,Z1553⟩,⟨(R u113 Z2603 113),Z7229,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3613⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5399 u20 20) u84 84) u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1821,Z6224,Z1821,Z1821⟩,⟨(R u103 Z2821 103),(R Z7664 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3875⟩⟩,⟨⟨⟨Z35,Z4476,Z35,Z35⟩,⟨Z1229,Z5555,Z1229,Z1229⟩,⟨Z2198,Z6644,Z2198,Z2198⟩,⟨(R u60 Z3067 60),(R Z7831 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z294 u72 72),Z5098,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u60 Z1417 60),(R Z5688 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2507 113),(R Z6963 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩,⟨⟨(R u76 Z595 76),(R (R Z5323 u20 20) u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5980,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R Z2675 u124 124),(R Z7375 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3651⟩,⟨⟨(R u29 Z1044 29),Z5432,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,Z6384,Z1837,Z1837⟩,⟨Z2856,(R Z7706 u104 104),Z2856,Z2856⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z5587,Z1307,Z1307⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z6708 u64 64),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5121 u107 107),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u29 Z1483 29),(R Z5733 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2524 49),Z6998,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z696,(R (R (R Z5345 u20 20) u84 84) u106 106),Z696,Z696⟩,⟨(R Z1658 u80 80),Z6052,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2742,Z7547,Z2742,Z2742⟩,Z3759⟩,⟨⟨Z1125,Z5459,Z1125,Z1125⟩,⟨(R Z1870 u104 104),(R Z6448 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2893,Z7735,Z2893,Z2893⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4652 u106 106) u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,(R Z5619 u107 107),Z1354,Z1354⟩,⟨(R u45 Z2331 45),(R Z6828 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3242⟩,⟨⟨Z406,Z5146,Z406,Z406⟩,⟨(R u29 Z1505 29),(R Z5774 u107 107),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),Z7025,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩,⟨⟨(R u16 Z793 16),(R (R Z5371 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1754,Z6136,Z1754,Z1754⟩,⟨Z2776,Z7641,Z2776,Z2776⟩,Z3823⟩,⟨⟨Z1148,(R Z5495 u107 107),Z1148,Z1148⟩,⟨Z1969,Z6512,Z1969,Z1969⟩,⟨Z2965,Z7766,Z2965,Z2965⟩,(R (R Z4296 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4402,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1198,Z5531,Z1198,Z1198⟩,⟨(R u8 Z2048 8),Z6596,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z3047 u124 124),(R Z7806 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u8 Z250 8),(R (R (R Z5082 u20 20) u84 84) u107 107),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1401,Z5658,Z1401,Z1401⟩,⟨(R u16 Z2444 16),(R Z6868 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,(R Z3315 u124 124)⟩,⟨⟨Z502,Z5186,Z502,Z502⟩,⟨(R u29 Z1564 29),(R Z5846 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),Z7281,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩,⟨⟨Z936,(R (R (R Z5406 u20 20) u84 84) u107 107),Z936,Z936⟩,⟨Z1825,Z6272,Z1825,Z1825⟩,⟨(R u103 Z2830 103),Z7671,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4516,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5568 u106 106),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2211,Z6660,Z2211,Z2211⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7841 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z298,Z5103,Z298,Z298⟩,⟨Z1440,Z5700,Z1440,Z1440⟩,⟨(R u113 Z2511 113),Z6975,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3413⟩,⟨⟨(R u76 Z605 76),(R (R Z5330 u20 20) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1628 u64 64),Z5996,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7505,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3707⟩,⟨⟨(R u93 Z1082 93),Z5438,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z6400 u64 64),Z1848,Z1848⟩,⟨Z2867,Z7715,Z2867,Z2867⟩,Z4148⟩⟩,⟨⟨⟨Z87,(R Z4564 u106 106),Z87,Z87⟩,⟨Z1322,Z5597,Z1322,Z1322⟩,⟨(R u45 Z2308 45),(R Z6723 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3196⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z5126,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1488 93),(R Z5739 u107 107),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2528 49),(R Z7008 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5353 u20 20) u84 84),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z7573,Z2750,Z2750⟩,Z3763⟩,⟨⟨Z1134,(R Z5466 u106 106),Z1134,Z1134⟩,⟨Z1924,(R Z6464 u104 104),Z1924,Z1924⟩,⟨(R u113 Z2927 113),(R Z7741 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4258 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4686 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,Z5624,Z1358,Z1358⟩,⟨(R u45 Z2335 45),(R Z6840 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z441 65),(R Z5159 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),(R (R Z5796 u106 106) u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2575,(R Z7035 u64 64),Z2575,Z2575⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5376 u20 20) u84 84) u107 107),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),Z6152,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2783,Z7646,Z2783,Z2783⟩,Z3827⟩,⟨⟨Z1167,Z5505,Z1167,Z1167⟩,⟨(R Z1973 u104 104),Z6528,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2994 u124 124),(R Z7773 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R (R Z4308 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4426,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1205,(R Z5536 u107 107),Z1205,Z1205⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z6612 u104 104),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R Z3051 u107 107),(R Z7815 u104 104),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u8 Z263 8),Z5088,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1407,Z5670,Z1407,Z1407⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6881,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3326⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z5313 u20 20) u84 84),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1581 93),Z5864,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),(R Z7312 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩,⟨⟨(R Z959 u20 20),(R (R Z5411 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1829,Z6352,Z1829,Z1829⟩,⟨Z2841,(R Z7684 u64 64),Z2841,Z2841⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4528 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5573 u107 107),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u60 Z2245 60),Z6676,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7847 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z5109 u107 107),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5711 u107 107),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2515 113),(R Z6981 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3427⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5335 u20 20) u84 84),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1645,Z6012,Z1645,Z1645⟩,⟨(R u113 Z2708 113),(R Z7531 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3716⟩,⟨⟨Z1107,Z5445,Z1107,Z1107⟩,⟨Z1858,Z6416,Z1858,Z1858⟩,⟨Z2873,(R Z7722 u64 64),Z2873,Z2873⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4593 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1335,Z5603,Z1335,Z1335⟩,⟨(R u109 Z2315 109),Z6741,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209⟩,⟨⟨(R u8 Z366 8),(R Z5132 u107 107),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1493 93),Z5746,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),(R Z7012 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩,⟨⟨(R u79 Z767 79),(R (R Z5359 u20 20) u84 84),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1723,Z6084,Z1723,Z1723⟩,⟨Z2763,(R Z7610 u104 104),Z2763,Z2763⟩,Z3774⟩,⟨⟨Z1140,Z5476,Z1140,Z1140⟩,⟨Z1940,Z6480,Z1940,Z1940⟩,⟨(R u113 Z2939 113),(R Z7746 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4273 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4704,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R Z5637 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2339 45),(R Z6847 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3294⟩,⟨⟨Z459,Z5164,Z459,Z459⟩,⟨(R u93 Z1529 93),(R Z5801 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),Z7116,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5381 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z6184,Z1789,Z1789⟩,⟨Z2787,(R Z7652 u104 104),Z2787,Z2787⟩,Z3858⟩,⟨⟨Z1177,(R Z5514 u106 106),Z1177,Z1177⟩,⟨(R u103 Z2016 103),Z6544,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7784,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4450,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1215 8),Z5541,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2156,(R (R Z6628 u64 64) u104 104),Z2156,Z2156⟩,⟨(R u60 Z3060 60),Z7821,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z290,Z5093,Z290,Z290⟩,⟨Z1411,Z5675,Z1411,Z1411⟩,⟨(R u49 Z2490 49),Z6914,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3337⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5317 u20 20) u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5960,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u60 Z2645 60),Z7336,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3642⟩,⟨⟨(R Z985 u84 84),Z5420,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1833,Z6368,Z1833,Z1833⟩,⟨Z2847,Z7694,Z2847,Z2847⟩,(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),Z5580,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,Z6692,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7852 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z5114,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u29 Z1471 29),Z5721,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2519 113),Z6990,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3456⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R (R Z5340 u20 20) u84 84),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1654,Z6024,Z1654,Z1654⟩,⟨Z2731,(R Z7542 u104 104),Z2731,Z2731⟩,Z3724⟩,⟨⟨Z1116,Z5452,Z1116,Z1116⟩,⟨(R Z1865 u104 104),Z6432,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2881,(R Z7731 u64 64),Z2881,Z2881⟩,Z4174⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4604,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1347,(R Z5610 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2325 109),Z6822,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5139,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1500,Z5757,Z1500,Z1500⟩,⟨(R u113 Z2552 113),Z7017,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3530⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R Z5366 u20 20) u84 84) u106 106),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1736,Z6096,Z1736,Z1736⟩,⟨Z2772,Z7633,Z2772,Z2772⟩,Z3800⟩,⟨⟨Z1144,(R (R Z5488 u106 106) u107 107),Z1144,Z1144⟩,⟨Z1957,Z6496,Z1957,Z1957⟩,⟨Z2952,(R Z7753 u64 64),Z2952,Z2952⟩,(R (R Z4280 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4730,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1380,Z5645,Z1380,Z1380⟩,⟨(R u109 Z2363 109),Z6854,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3304⟩,⟨⟨(R Z481 u12 12),(R Z5176 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1533 93),Z5807,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2589 49),(R Z7172 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3589⟩,⟨⟨Z926,(R (R Z5386 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1815 u107 107),(R Z6204 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2809,Z7658,Z2809,Z2809⟩,Z3866⟩,⟨⟨Z1182,Z5519,Z1182,Z1182⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6560,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u60 Z3003 60),Z7794,(R u60 Z3003 60),(R u60 Z3003 60)⟩,Z4352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25433 ok25433)
