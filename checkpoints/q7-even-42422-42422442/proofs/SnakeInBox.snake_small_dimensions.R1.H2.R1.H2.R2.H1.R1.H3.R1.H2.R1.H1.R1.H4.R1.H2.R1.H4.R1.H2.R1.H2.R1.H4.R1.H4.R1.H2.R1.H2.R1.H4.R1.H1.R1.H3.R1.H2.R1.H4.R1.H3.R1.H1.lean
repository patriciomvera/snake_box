import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s36650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8560226075896518934540) (lf 57349)) (node (lf 127005875364007) (lf 1144013269854871604) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 9298077839840896450600) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1130531059214909452) (lf 1990891) (lf 1990891))) (node (node (lf 4899282953) (lf 3473761) (lf 9076861016248450646038) (lf 4899282953)) (node (lf 1062952877763674276) (lf 123158389325908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663115) (lf 819750795330633774) (lf 1663115) (lf 1663115)) (node (lf 7315742795) (lf 1062934734277804054) (lf 7315742795) (lf 7315742795))) (node (node (lf 7748434236364146507923) (lf 810733699330375708) (lf 1062963868517138502) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 112162400469046) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662517) (lf 972885282054144068) (lf 16443662517) (lf 16443662517))) (node (node (lf 14832345237) (lf 1008913530189774888) (lf 14832345237) (lf 14832345237)) (node (lf 2056383) (lf 9298023791147809767454) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1144052852273938516) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 5534662808028219293704) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204363) (lf 3522875) (lf 738668408912248846) (lf 1204363)) (node (lf 57728185999399) (lf 900825489529700416) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 95669054717996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 85221681184782) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 8707800041680603316260) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 1144031966183538774) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 112161863598126) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590572) (lf 1044925280483049499) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2080563219) (lf 13087506460) (lf 9076861052532334362712) (lf 2080563219)) (node (lf 100617327796375) (lf 9298023790048298139676) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917878962176150) (lf 112163071557696) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880247) (lf 138003205521478) (lf 16577880247) (lf 16577880247))) (node (node (lf 15101075613) (lf 918841537910636588) (lf 15101075613) (lf 15101075613)) (node (lf 8389107741) (lf 9372080983420424912926) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 1130484879457419272) (lf 6510338135) (lf 6510338135)) (node (lf 17114833089) (lf 8707538817509052563464) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 7969669061156398088212) (lf 4630814725)) (node (lf 128105521160359) (lf 1135014321366990912) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 819749695819005996) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 828747553519894548) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3211639) (lf 9076734924254977064998) (lf 918828891447050372)) (node (lf 3691421747) (lf 1144052854756982908) (lf 3691421747) (lf 3691421747)) (node (lf 122059750981774) (lf 7527136372163099492404) (lf 122059750981774) (lf 122059750981774)) (node (lf 69826438324271) (lf 1130517866820010022) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870385950048390) (lf 107212987596830) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 139648446742556) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509769) (lf 918844280784126024) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896665) (lf 1071971070926241872) (lf 16577896665) (lf 16577896665))) (node (node (lf 88253503491431971867082756) (lf 878300895061114926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 9297942731852075089960) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 972862740790706184) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 882780298453483528) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 9076861015148939018260) (lf 1543626759)) (node (lf 15772000427) (lf 963882483530252364) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 9298077842039919706156) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760200) (lf 1130537656821645332) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 122893) (lf 3359103) (lf 972885277557702724) (lf 122893)) (node (lf 93091568025198314593337364) (lf 756690504942682140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102158438002440724053245970) (lf 138550545711156) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 972878684984377400) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933637640) (lf 878297596123529256) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 516157) (lf 6715398556030482104350) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1008918473160163404) (lf 1810635) (lf 1810635)) (node (lf 1777849) (lf 1130537662458789992) (lf 1777849) (lf 1777849))) (node (node (lf 8412526040113757855906) (lf 918841538447507508) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 9371765736944066543656) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130485979237498892) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 9076861008551869251592) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548871) (lf 3277107) (lf 6051198666989325418510) (lf 548871)) (node (lf 8486285992611741450374) (lf 100066497560630) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 1134999473396285480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1098963530625744908) (lf 1990819) (lf 1990819))) (node (node (lf 109960357789828) (lf 3162467) (lf 8560036937906308562980) (lf 109960357789828)) (node (lf 1062952877763625100) (lf 138549404860500) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 7379562416274619760686) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1130537656955863062) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704687637) (lf 878301993364799516) (lf 1098997064119550022) (lf 5704687637)) (node (lf 65424767508519) (lf 8264952078723155656732) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1144014369366638646) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 1062957274601717828) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 1134999476013858856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 918821191039942686) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 139652339056726) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 5534689829625983565832) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3408193) (lf 8707601871202370748430) (lf 1597587)) (node (lf 7046766629) (lf 105558753960000) (lf 7046766629) (lf 7046766629)) (node (lf 48933166964805) (lf 7084360466799689891884) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1044920335231418382) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3342701) (lf 9076861023945032040484) (lf 5167620109)) (node (lf 1071961176664260750) (lf 15033983072) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 117659421818926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 1130533259848810532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838921751) (lf 1144021518205829148) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 9298059818845317169180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 1008911876090396736) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 138004547862598) (lf 16577781943) (lf 16577781943))) (node (node (lf 15033958558) (lf 963877534184423468) (lf 15033958558) (lf 15033958558)) (node (lf 12953559197) (lf 7379472340983537303592) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 1130493675550572552) (lf 6376054815) (lf 6376054815)) (node (lf 2072801) (lf 8560027915313891016712) (lf 2072801) (lf 2072801)))) (node (node (node (lf 13221568645) (lf 3408201) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 128104447385737) (lf 109956800512067) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 7527136367765052981292) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 85222083837972) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3309943) (lf 7969876246530466807864) (lf 1171471)) (node (lf 12148170899) (lf 6641539521041959993372) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 8265042163909842763828) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718443) (lf 1130531060959739942) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825393685) (lf 1008913529518686238) (lf 3825393685) (lf 3825393685)) (node (lf 11511056563710617616424) (lf 7379454321087469649950) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 123159866687688) (lf 13422461000) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023609) (lf 1044953871208480856) (lf 2023609) (lf 2023609))) (node (node (lf 88255274414894044026257412) (lf 1008913530592428078) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 7379508369780556333096) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 1062934733338279944) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3358987) (lf 9076680864566774104072) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 7674593214670058078230) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 13690830883) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249731208) (lf 8265105209906579554348) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059530792) (lf 1130493676490096662) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 106505) (lf 3506559) (lf 7969930296323065118788) (lf 106505)) (node (lf 134702322573477) (lf 9371702679952213475356) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089988771729391762) (lf 7527136373262611120182) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 1062950677531951160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221203) (lf 878301994170105896) (lf 221203) (lf 221203)) (node (lf 516147) (lf 9297942726354516951070) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 9298122895628379537484) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 1130534364192292972) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 963869287243235380) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 8265006128515753967656) (lf 12953559225) (lf 12953559225)) (node (lf 876611) (lf 1130494775330652172) (lf 876611) (lf 876611)) (node (lf 3408159) (lf 8707538819708075819020) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 6789077437138304417806) (lf 1138821)) (node (lf 2751782949) (lf 1008906378532118582) (lf 2751782949) (lf 2751782949)) (node (lf 125907571875973) (lf 123156577386536) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 1130485979371716622) (lf 7315726437) (lf 7315726437))) (node (node (lf 109962438189188) (lf 3309923) (lf 8707691955289546227748) (lf 109962438189188)) (node (lf 7449468967) (lf 139646433132611) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947140) (lf 105564793733166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 828752501791981604) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626117) (lf 918841536836894748) (lf 8707836094666878156880) (lf 99516339626117)) (node (lf 65424633159703) (lf 7527091322972686172188) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 138550679928886) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260727) (lf 1098986071620747332) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613777399822) (lf 783720904101576748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 10603888670) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 137999849668635) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 7674512142180183867400) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 7969822180245194080270) (lf 1409359877)) (node (lf 3825541129) (lf 1008911876090257472) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874311) (lf 7896017206044386557996) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1071941932995690510) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 3285391) (lf 7674728331454972461094) (lf 112710479093899)) (node (lf 4362461225) (lf 16912449571) (lf 4362461225) (lf 4362461225)) (node (lf 8707854107422429315212) (lf 9372080992216517935150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1130538757407031332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 819741998096760862) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 9298077833243826683932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 8265105220901695832128) (lf 5973401685) (lf 5973401685)) (node (lf 135805995245751) (lf 135250333057094) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 352291) (lf 11544059948) (lf 352291) (lf 352291)) (node (lf 16980091061) (lf 9297933724652820332584) (lf 16980091061) (lf 16980091061)) (node (lf 17114603743) (lf 1130504670667014152) (lf 17114603743) (lf 17114603743)) (node (lf 139654889996480) (lf 7969741112153366380552) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 7231952420594004721684) (lf 11074183301)) (node (lf 1044928033423917192) (lf 13423108168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013061) (lf 9298023798844391161900) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 972862741596012564) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 3219847) (lf 1044936275599605816) (lf 10671480971)) (node (lf 16308920467) (lf 9371657643955939688476) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 7896125296833490157620) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 1130534359494672422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5973155863) (lf 1134996726899245086) (lf 5973155863) (lf 5973155863)) (node (lf 106115288719529) (lf 92369580261406) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 9298122893429356281928) (lf 761883) (lf 761883)) (node (lf 2007273) (lf 1071975468972752984) (lf 2007273) (lf 2007273))) (node (node (lf 99517145063557) (lf 13087653934) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 9297969753449839362088) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 1098963530357309448) (lf 1843423) (lf 1843423)) (node (lf 3178773) (lf 1098953083654291464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9076626829067826954262) (lf 11208302727)) (node (lf 7315234853) (lf 1135019269370642508) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 9371954890327439704108) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 1130504671606538262) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3422724115) (lf 878288799225069596) (lf 9002947964452679057476) (lf 3422724115)) (node (lf 134702591025301) (lf 7527046286976412385308) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 9298023804341949300790) (lf 48933972254741) (lf 48933972254741)) (node (lf 64329148440629) (lf 1130537659237564472) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269907) (lf 900812295390167080) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 9372081008709192351820) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 1130538762238869612) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 1008905279020490804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 900812290088566824) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 8560027917512914272268) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 9076473702282449567758) (lf 1138823)) (node (lf 3825541159) (lf 1135007172595253302) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 6641611587432091074604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 1130494775464869902) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3260777) (lf 936838887815823396) (lf 11476770955)) (node (lf 131403384971431) (lf 14362894422) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 7896107279136445759534) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 90170355925028) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 98966046916740) (lf 1008892084880957468) (lf 9076843033735778336848) (lf 98966046916740)) (node (lf 93696104730989123407757334) (lf 9371765730346996776988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 109964048269376) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975031351) (lf 114359611818054) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140077751713934) (lf 878300894926897196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 9298122870339612098590) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1130480481410842632) (lf 14832738461) (lf 14832738461)) (node (lf 17114783983) (lf 7231799291609604079624) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 9076770939857856561166) (lf 2483134469)) (node (lf 101716168335525) (lf 12885450816) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 9371756731943835041836) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1130485979774369812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3195253) (lf 7969930279830390702118) (lf 112711552835717)) (node (lf 532525) (lf 17046683683) (lf 532525) (lf 532525)) (node (lf 14966988943) (lf 7896026217641687826484) (lf 14966988943) (lf 14966988943)) (node (lf 1135037413930401964) (lf 1130511269750145062) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782145159) (lf 900827138461597726) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813353) (lf 8265105201110486532124) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287332425) (lf 123158187999296) (lf 53332287332425) (lf 53332287332425)) (node (lf 135805189939383) (lf 1044949473161969744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1400995) (lf 1135014320024813612) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 7527055300772736909352) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 85221278531592) (lf 2089183) (lf 2089183)) (node (lf 3293443) (lf 7674674271766769500168) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3490125) (lf 7969876226739257507860) (lf 1105927)) (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 109962706092076) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 1062934734143586324) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3441021) (lf 8707800052675719594040) (lf 11745222791)) (node (lf 64325255864357) (lf 6715371533333206204444) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 8265105214304626065460) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 1130511270958104632) (lf 1990771) (lf 1990771))) (node (node (lf 5973155849) (lf 1144001175226966046) (lf 5973155849) (lf 5973155849)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 138551887888456) (lf 680011) (lf 680011)) (node (lf 16443580601) (lf 1062977065811017832) (lf 16443580601) (lf 16443580601))) (node (node (lf 125906229502117) (lf 819754099167117364) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 819747496795750440) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 698136016963354636) (lf 15101272273) (lf 15101272273)) (node (lf 3490073) (lf 8560262102494514708488) (lf 3490073) (lf 3490073)))) (node (node (node (lf 747680011046158471) (lf 3318163) (lf 7969930271034297679894) (lf 747680011046158471)) (node (lf 130303739125925) (lf 117653516222531) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 7379508373079091216430) (lf 1679563) (lf 1679563)) (node (lf 15638012073) (lf 1130517865746268182) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161191059) (lf 774704902311346204) (lf 9076770969544670511172) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 9297933718055750565916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 109963377180726) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64328208916533) (lf 107762541969476) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10478164998020038606868) (lf 107213658685480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 7379562407478526738462) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1144031961552699476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 68727329366109) (lf 6789032397843495747592) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 100616656707719) (lf 1135006073083625524) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 9298059825442386935848) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1130517865075179532) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 7969822179145682452492) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 8707800028486463782924) (lf 286725)) (node (lf 127005338427527) (lf 864791194952532022) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412128261) (lf 9371864816135868874792) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 1062934733606715404) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111943) (lf 3490145) (lf 6789149506826970382372) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 1335380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 7896026214343152943150) (lf 1679437) (lf 1679437)) (node (lf 7449960523) (lf 1130533258909286422) (lf 7449960523) (lf 7449960523))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1098992666072973382) (lf 1220629)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9371864823832450269238) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 1130522266879852612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12684861581) (lf 11274616867) (lf 12684861581) (lf 12684861581)) (node (lf 1466539) (lf 7896107270340352737310) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 123159664394326) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 6789041405042750504968) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335435) (lf 3277117) (lf 7674584203072756809742) (lf 1335435)) (node (lf 57727112241161) (lf 900825483422752832) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 9297942734051098345516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 137998239318030) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3195245) (lf 8781587017975575740452) (lf 1155085)) (node (lf 855780147877691534) (lf 15033172003) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960662733) (lf 11677630510) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429720636300764741676) (lf 1044925283906158628) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3691175955) (lf 1134996726765027356) (lf 9076861061328427384936) (lf 3691175955)) (node (lf 135801968418967) (lf 900805693018800156) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 9298077853035035983936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 127553751547974) (lf 17114783959) (lf 17114783959))) (node (node (lf 12886196380) (lf 94563637682220) (lf 12886196380) (lf 12886196380)) (node (lf 95509714830349899516968988) (lf 6420241649148895789096) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8523620447) (lf 698140414741495816) (lf 8523620447) (lf 8523620447)) (node (lf 2089185) (lf 6125057697579801018376) (lf 2089185) (lf 2089185)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9002686729286012026900) (lf 9463472261)) (node (lf 128104447402121) (lf 1144019866924638272) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 100067101294636) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 1130504671472320532) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707914) (lf 3228023) (lf 9076861025044543668262) (lf 918828892453707914)) (node (lf 7717969971) (lf 1144052852273938499) (lf 7717969971) (lf 7717969971)) (node (lf 130855844003982) (lf 105565196386356) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826438291503) (lf 972868789379727398) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963870386419851398) (lf 963857187447791646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543157) (lf 9372080982320913285148) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 112163608428616) (lf 15101272279) (lf 15101272279)) (node (lf 16577896633) (lf 1130534362313244752) (lf 16577896633) (lf 16577896633))) (node (node (lf 88255274414894044227608610) (lf 900827139535339566) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 9371729708147047514152) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1130522262853320712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 7674728314962298044424) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 7674584207470803320854) (lf 2617368583)) (node (lf 11745452171) (lf 1008918477656555596) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 11543412780) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760168) (lf 1107970730417373204) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 5435940877) (lf 3383707) (lf 1044942872669372484) (lf 5435940877)) (node (lf 101716973740197) (lf 7895963154052764991516) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 139650057355316) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1130522266074546232) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056277933621256) (lf 810740302842593320) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 499763) (lf 7379481342685233922078) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 13690896460) (lf 2056413) (lf 2056413)) (node (lf 15638143161) (lf 1108013062084804712) (lf 15638143161) (lf 15638143161))) (node (node (lf 8412490009117514285188) (lf 98966985932852) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 7379562412976084877352) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 738675560435449868) (lf 942183) (lf 942183)) (node (lf 3490077) (lf 6051171644292049518604) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 7674512145478718750734) (lf 548883)) (node (lf 8486322021408760414342) (lf 100061195821110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 117659019165736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 1130537656284774412) (lf 1597603) (lf 1597603))) (node (node (lf 900812293645844612) (lf 3195235) (lf 7231952429390097743908) (lf 900812293645844612)) (node (lf 1433647) (lf 138546787287107) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7527136368864564609070) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1107970730551590934) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 864780749122306076) (lf 1108004263508508742) (lf 46732801187861)) (node (lf 65424767508503) (lf 98966515908636) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 117659958689846) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980596) (lf 1130533261996294212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302559) (lf 1135014319756378152) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 112160789856286) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 138553498501216) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 6051198663690790535176) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 9002749776382260445198) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 963875884313002048) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 7379508371979579588652) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1130531059349127182) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167751181) (lf 3162479) (lf 7674674288259443916838) (lf 5167751181)) (node (lf 1071961176664227982) (lf 1135030262339436640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 123156980039726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 1071946881670430756) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9371846795140289593372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 12885590080) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 130852286480454) (lf 16577650871) (lf 16577650871))) (node (node (lf 15033958556) (lf 1008900885470511148) (lf 15033958556) (lf 15033958556)) (node (lf 16980123837) (lf 7527046293573482151976) (lf 16980123837) (lf 16980123837)) (node (lf 8523603999) (lf 747682759421771784) (lf 8523603999) (lf 8523603999)) (node (lf 2072769) (lf 8707601867903835865096) (lf 2072769) (lf 2072769)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 6789149498030877360148) (lf 10000375941)) (node (lf 128105521160329) (lf 963880284506996808) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 864785692092792876) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 137998641971220) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080497675) (lf 3342711) (lf 8560172056890246201400) (lf 2080497675)) (node (lf 16308936883) (lf 711654508668895260) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 109963242962996) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1062940781927301158) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972877333) (lf 10603487262) (lf 5972877333) (lf 5972877333)) (node (lf 106115288719541) (lf 7527028273677414498334) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1144024264971288648) (lf 778333) (lf 778333)) (node (lf 16577798361) (lf 1130531064315183192) (lf 16577798361) (lf 16577798361))) (node (node (lf 99517413531813) (lf 11677319203) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 7527082322370501181480) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 1130533257969762312) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490059) (lf 936823494653034504) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 828744799506333718) (lf 4765048839)) (node (lf 1417261) (lf 13690830915) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 117659287601196) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1621353596925313064) (lf 747682760361295894) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 5435924489) (lf 3539327) (lf 8560226106682844512324) (lf 5435924489)) (node (lf 134702322573461) (lf 6641602571436743295004) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 864791189650931766) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 1130533261190987832) (lf 2007157) (lf 2007157))) (node (node (lf 221195) (lf 864783498371137576) (lf 221195) (lf 221195)) (node (lf 516123) (lf 6715425577628246376478) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 123158993305676) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 1099008061853302892) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952419553314) (lf 963869282075697204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1581245) (lf 105564391079976) (lf 1581245) (lf 1581245)) (node (lf 942147) (lf 828747552983023628) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 7231862344203410636812) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 675618014128947214) (lf 1204357)) (node (lf 31338833174565) (lf 12215148598) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649893058) (lf 138549740404776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852597349) (lf 738675560569667598) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033271307) (lf 3178857) (lf 882795691616272420) (lf 5033271307)) (node (lf 7449468943) (lf 139651063988308) (lf 7449468943) (lf 7449468943)) (node (lf 100344237589254090412032012) (lf 9298023799943902789678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1130504672546062372) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810733704834072708) (lf 89620667334684) (lf 9076770976141740277840) (lf 810733704834072708)) (node (lf 93694038668630720082395158) (lf 819740899725983772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 139650191573046) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 65428660084791) (lf 1130537660042870852) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10671546511) (lf 878297596391964716) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 1134993975838146590) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 138004279394331) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 7969660047360073564168) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 972855590743752718) (lf 2483101701)) (node (lf 7046897705) (lf 1008913531800387648) (lf 7046897705) (lf 7046897705)) (node (lf 44535120453641) (lf 8264952087519248678956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1130534357884059662) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3309935) (lf 7969876236634862157862) (lf 112711552835723)) (node (lf 385065) (lf 16912769148) (lf 385065) (lf 385065)) (node (lf 8707854109071898083468) (lf 7084369478396991160372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 828753601303609382) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 100615985488007) (lf 878301993499017246) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 10469670940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 117660629778496) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323415) (lf 138005219033158) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 417827) (lf 11543273516) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 6641611585233067819048) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 882790748243132424) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 8560036922513145774088) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 7674674278363839266836) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 13422362691) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035269) (lf 9371810775139363586092) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1130522263658627092) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3375485) (lf 1107986671322316856) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 6346436651858344083484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 112162266251316) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 1130537658029604902) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825377289) (lf 1134993975838007326) (lf 3825377289) (lf 3825377289)) (node (lf 12953526455) (lf 9371702681051725103134) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 123158724870216) (lf 778323) (lf 778323)) (node (lf 2007257) (lf 1130534362850115672) (lf 2007257) (lf 2007257))) (node (node (lf 125906229469349) (lf 1135002774548742190) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 7084369471799921393704) (lf 12953575583) (lf 12953575583)) (node (lf 15101305049) (lf 1130537656016338952) (lf 15101305049) (lf 15101305049)) (node (lf 3375385) (lf 7969930263337716285448) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 7969876227838769135638) (lf 10134610055)) (node (lf 7315234829) (lf 1144026463994478659) (lf 7315234829) (lf 7315234829)) (node (lf 7181279307) (lf 138550008840236) (lf 7181279307) (lf 7181279307)) (node (lf 15638241481) (lf 882790749182656534) (lf 15638241481) (lf 15638241481))) (node (node (lf 82814444134824463330082835) (lf 756694358065217564) (lf 9076734940747651481668) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 7895981168451274506268) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 7527172402059630149686) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300565) (lf 1107986673805738040) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269899) (lf 900827139132686376) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 7379517371482252951582) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1008923970718318676) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 1130538762373087342) (lf 2056435) (lf 2056435))) (node (node (lf 100617059377319) (lf 1008913530995081268) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 7896107275837910876200) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 85221546967052) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 6789149493632830849036) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 6125057700878335901710) (lf 1204359)) (node (lf 2751782921) (lf 1135007169977540662) (lf 2751782921) (lf 2751782921)) (node (lf 1026932878448541828) (lf 7084333445201925619756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693637) (lf 1130504671069667342) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3309929) (lf 972867685371658276) (lf 13624254603)) (node (lf 131403384971407) (lf 1135024764781297750) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 109962840309806) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792429613) (lf 137999715713060) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 810733704834072708) (lf 1008913529384468508) (lf 8781713142954398154832) (lf 810733704834072708)) (node (lf 101717107957927) (lf 7527136358968959959068) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 9371846814931498893376) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086116386390070) (lf 138002668585030) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12953313437) (lf 819749701120606252) (lf 12953313437) (lf 12953313437)) (node (lf 8389107765) (lf 123155906297886) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 698136016694919176) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 675614715594063880) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 9076861011850404134926) (lf 4630618117)) (node (lf 92919941079177) (lf 13087801408) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 7084369473998944649260) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1130493676355878932) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3277173) (lf 8560226090190170095654) (lf 112711552966797)) (node (lf 532521) (lf 17046986878) (lf 532521) (lf 532521)) (node (lf 16040730767) (lf 100067638165556) (lf 16040730767) (lf 16040730767)) (node (lf 9298226494919463764140) (lf 91269867552806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 819742003734659206) (lf 918841536971112478) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 117658213859356) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 138551351017536) (lf 6510288981) (lf 6510288981)) (node (lf 9372058511608756486326) (lf 1130531063778312272) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 1144008871808360492) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 783718699776720936) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 137997836664840) (lf 1826975) (lf 1826975)) (node (lf 3318163) (lf 7969822176946659196936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 972858889278636052) (lf 1006706695)) (node (lf 3154485291) (lf 112155823800387) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 918828887621337132) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130533258775068692) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745353871) (lf 3473789) (lf 9076770962947600744504) (lf 11745353871)) (node (lf 64325255864341) (lf 7084306414808068325404) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 117659824472116) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913395) (lf 138001057890360) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261038683465875464) (lf 1144021518340046878) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12416622761) (lf 94568603549726) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608356753915930) (lf 139651399532616) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443449529) (lf 1130533264412213352) (lf 16443449529) (lf 16443449529))) (node (node (lf 125905692565637) (lf 878301994975412276) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 8264961092519480180776) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 698139315498287116) (lf 15101272273) (lf 15101272273)) (node (lf 3375389) (lf 8707836055084459556872) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3375457) (lf 8560226081394077073430) (lf 1122313)) (node (lf 130304812884133) (lf 117660831105108) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 810743596075876398) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 1130522263792844822) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 9076861041537218084932) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9371720694350722990108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 9298059833138968330294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 138001863196740) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10478164998020038606860) (lf 963862685005930536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 7527136360068471586846) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 15033172052) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 7674476113383164837896) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127005875314855) (lf 1135006070465912884) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 9371846801737359360040) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 972862741059141644) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 936825693676290060) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 8781587004781436207116) (lf 548869)) (node (lf 6715398561535624495238) (lf 864791188510081078) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943860034904130) (lf 963862685006069800) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 1130533258238197772) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3514795) (lf 747687702794911780) (lf 110512261111941)) (node (lf 1062952877763674252) (lf 688195) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 42336231399437) (lf 100067235512366) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261412394) (lf 1071941933532561430) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3557007381) (lf 819744752848519196) (lf 1107999865461932102) (lf 3557007381)) (node (lf 65424767508531) (lf 9371729701549977747484) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426915254343) (lf 12214501430) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549813) (lf 1044942876092203076) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832345229) (lf 11275624488) (lf 14832345229) (lf 14832345229)) (node (lf 1466523) (lf 8265042151815214858270) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 9298167937122211463254) (lf 6241820749) (lf 6241820749)) (node (lf 16980549869) (lf 7674485120582419595272) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7969732108252646506510) (lf 1597579)) (node (lf 3825541157) (lf 900827140743299136) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 9371729710346070769708) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 936833944174329870) (lf 15906709733) (lf 15906709733))) (node (node (lf 1946263563) (lf 3244397) (lf 9002947946860493013028) (lf 1946263563)) (node (lf 1071961176664260774) (lf 15033720928) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 1135002771931168814) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1130531060825522212) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3691241495) (lf 1135014318951071772) (lf 9076870070726705397868) (lf 3691241495)) (node (lf 105015642742935) (lf 8265042150715703230492) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 9371864829330008408128) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783927) (lf 138004279394374) (lf 17114783927) (lf 17114783927))) (node (node (lf 15033680028) (lf 107213927120940) (lf 15033680028) (lf 15033680028)) (node (lf 12953559221) (lf 6641602578033813061672) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1130485978969063432) (lf 6510338079) (lf 6510338079)) (node (lf 2089153) (lf 6789140484234552836104) (lf 2089153) (lf 2089153)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 7674584206371291693076) (lf 10000343173)) (node (lf 101716168319113) (lf 918844286085726280) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 9297978762848117375020) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 882790749048438804) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 882806686732550200) (lf 7527046286980775231620)) (node (lf 92487031301390908245950482) (lf 1144052856904466556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978771065159822) (lf 900818887158333492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503584176538450182190) (lf 1130522264866586662) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7896026205551422750854) (lf 963877533244899358) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 6346436652957855711262) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 963880277192114248) (lf 14564384969) (lf 14564384969)) (node (lf 2023657) (lf 1130537660848177232) (lf 2023657) (lf 2023657))) (node (node (lf 88255274378863047984037892) (lf 918841538044854318) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 6715425583125804515368) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 1044920334828765192) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 7969876220142187741192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 8707601875600417259542) (lf 4764852231)) (node (lf 15772016811) (lf 1008918473160097859) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874766045380) (lf 1135001672419541036) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13282128667113555558440) (lf 1130538756333289492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 122889) (lf 3408255) (lf 1098986069003124804) (lf 122889)) (node (lf 101716973740181) (lf 92369446043676) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9372080995515052818484) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1044936279022436408) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 878300894658461736) (lf 237595) (lf 237595)) (node (lf 499739) (lf 783713202218582046) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1135019264605585484) (lf 1810587) (lf 1810587)) (node (lf 1108019664322756792) (lf 1130538761970434152) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8412526037914533249156) (lf 98961684193332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 7527136365566029725736) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 1130493675819008012) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 7674485122781442850828) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7969660050658608447502) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 963870381587324982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 9298122875837170237480) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1107970729880502284) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812293645844612) (lf 3228003) (lf 7674674287159932289060) (lf 900812293645844612)) (node (lf 3154468903) (lf 138551552344148) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 864786791604420654) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371454885892) (lf 900805692213452828) (lf 1108015258624950342) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 9297969746852769595420) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 123157516910646) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 1071964473856475204) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 1144006675268616232) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 9298077834343338311710) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 139653010145376) (lf 6241755165) (lf 6241755165)) (node (lf 69826975227967) (lf 6124985639985762959368) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1089541) (lf 3506497) (lf 9076536752677232869390) (lf 1089541)) (node (lf 57728185999397) (lf 963875879145463872) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 7527082324569524437036) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1062934733740933134) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3211631) (lf 8560118003799113007142) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1135030259721961539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 138550143057966) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 1130534359360454692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488019) (lf 810737553727979550) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 918820091528314908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1135012667535818816) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421719) (lf 138004682096710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 303139) (lf 1008913530458210348) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 8264916056523206393896) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1130494775062216712) (lf 15101321431) (lf 15101321431)) (node (lf 16980385985) (lf 6789149491433807593480) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 7674593213570546450452) (lf 11074117765)) (node (lf 828755251310133384) (lf 1008916274136809539) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 8265006130714777223212) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 936833944576983060) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154370575) (lf 3449251) (lf 936849882932101176) (lf 3154370575)) (node (lf 12282388627) (lf 86871887822876) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9371846808334429126708) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 1130533259983028262) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825393673) (lf 10603749406) (lf 3825393673) (lf 3825393673)) (node (lf 101717107974313) (lf 756691604454309918) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 8265105225299742343240) (lf 761939) (lf 761939)) (node (lf 16577798329) (lf 1062968269717995608) (lf 16577798329) (lf 16577798329))) (node (node (lf 95119098552453) (lf 11678277678) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 810740297540993064) (lf 8523341855) (lf 8523341855)) (node (lf 15101321433) (lf 1071941932593037320) (lf 15101321433) (lf 15101321433)) (node (lf 3358995) (lf 972852292208869384) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 7674674279463350894614) (lf 9597689991)) (node (lf 7315234859) (lf 13691805772) (lf 7315234859) (lf 7315234859)) (node (lf 1044953874766045320) (lf 123156845821996) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638257865) (lf 1130494776001740822) (lf 15638257865) (lf 15638257865))) (node (node (lf 663565) (lf 1597475) (lf 8707800059272789360708) (lf 663565)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 8265006136212335362102) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 1071957876786708536) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1286299) (lf 878307491728326696) (lf 1286299) (lf 1286299)) (node (lf 1007679) (lf 7527082316872943042590) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 138552156323916) (lf 1826971) (lf 1826971)) (node (lf 1007723) (lf 1130537662727225452) (lf 1007723) (lf 1007723))) (node (node (lf 88859811084653856798556166) (lf 963877534721294388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581241) (lf 9298023796645367906344) (lf 1581241) (lf 1581241)) (node (lf 106994141370981130044981282) (lf 1130504670935449612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 738667309400621068) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 7674521152677973508110) (lf 1335429)) (node (lf 22542605918217) (lf 12214362166) (lf 22542605918217) (lf 22542605918217)) (node (lf 918844288368394372) (lf 139649252048936) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258181) (lf 1130493675953225742) (lf 7047258181) (lf 7047258181))) (node (node (lf 80396297311661228071944203) (lf 3211625) (lf 7674728330355460833316) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 1008923977362178134) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 9371810776238875213870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 882795697320525860) (lf 1941613) (lf 1941613))) (node (node (lf 85771907383428) (lf 85767544659996) (lf 8707908152260916215888) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 100066027552796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 9372080996614564446262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162455) (lf 1107993270875504708) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12819095703) (lf 810742501865848876) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 1144001175227105310) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 138004547862555) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544365527102) (lf 9002677715489687502856) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 1107963581578133518) (lf 4630585349)) (node (lf 7046766601) (lf 12885426211) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745223) (lf 98967589650476) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 1130537656418992142) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3342703) (lf 936839987327451174) (lf 95118293049477)) (node (lf 532527) (lf 16912449603) (lf 532527) (lf 532527)) (node (lf 16040730827) (lf 7379517383576880857140) (lf 16040730827) (lf 16040730827)) (node (lf 1135037413930598572) (lf 1130504672680280102) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118208171532423) (lf 864780749256523806) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 1134992876326518812) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 9298122889031309770816) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323383) (lf 972891879123910736) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 13087637548) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 7084333443002902364200) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 1130511267736879112) (lf 17114587351) (lf 17114587351)) (node (lf 3195139) (lf 7231952413996934955016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 7969822183543728963604) (lf 13221798021)) (node (lf 1044936279962468488) (lf 13423370312) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455598217) (lf 7527172396562072010796) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1044920335634071572) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3391869) (lf 7969930289725995352120) (lf 96217938911367)) (node (lf 1482805) (lf 6420223628153316507676) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 9298077846437966217268) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 1130538757541249062) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972860937) (lf 1135014319085289502) (lf 5972860937) (lf 5972860937)) (node (lf 12416639145) (lf 6420241643651337650206) (lf 12416639145) (lf 12416639145)) (node (lf 778315) (lf 9298167929425630068808) (lf 778315) (lf 778315)) (node (lf 2007225) (lf 1130537661385048152) (lf 2007225) (lf 2007225))) (node (node (lf 125905424130181) (lf 1135014320159031342) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292335) (lf 7379517376979811090472) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 1107970729612066824) (lf 15101305041) (lf 15101305041)) (node (lf 3408153) (lf 8560226073697495678984) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 936831191234428950) (lf 11208351879)) (node (lf 59926403915789) (lf 1144026468625399884) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 139649520484396) (lf 5167996939) (lf 5167996939)) (node (lf 15638241449) (lf 1130511268676403222) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 878294296783290396) (lf 8560262135479863541828) (lf 10134659219)) (node (lf 134702322458773) (lf 8264916049926136627228) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045637) (lf 900819986669961270) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329300533) (lf 1130538758749208632) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286173) (lf 918841537642201128) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 100066161770526) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 14362001492) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 1130538762775740532) (lf 2056427) (lf 2056427))) (node (node (lf 96218610196615) (lf 12080144436) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 8265042157312772997160) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 137998105100300) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 7674593209172499939340) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 6789140487533087719438) (lf 1335431)) (node (lf 7046766631) (lf 1135014320695902262) (lf 7046766631) (lf 7046766631)) (node (lf 12027736550504451858498) (lf 7527055302971760164908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 882790748645785614) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3342697) (lf 7969930278730879074340) (lf 11476787339)) (node (lf 105015105872015) (lf 1135024762163740739) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 9298059828740921819182) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 972867689868099620) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 98966516703364) (lf 10940022812) (lf 9003074071839315427408) (lf 98966516703364)) (node (lf 101717107859607) (lf 864776895999770652) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 918839882737614912) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 118753161953307) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15100797085) (lf 900827139401121836) (lf 15100797085) (lf 15100797085)) (node (lf 4094009373) (lf 138549069316126) (lf 4094009373) (lf 4094009373)) (node (lf 1135030266232406172) (lf 1130481580922486792) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2089213) (lf 7674521149379438624776) (lf 2089213) (lf 2089213)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 6789077440436839301140) (lf 2483200005)) (node (lf 128104447402149) (lf 1135012670153392192) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 7379517379178834346028) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 747682760227078164) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 3309941) (lf 8707800042780114944038) (lf 774704907278172292)) (node (lf 1369129474180087848) (lf 17046683715) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16040845455) (lf 9297978767246163886132) (lf 16040845455) (lf 16040845455)) (node (lf 1135037413527748780) (lf 137999849930790) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 963857191810515078) (lf 89620801552414) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953558569) (lf 123155772080156) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 139650862661696) (lf 5973385289) (lf 5973385289)) (node (lf 2023669) (lf 1062963871671484496) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1144021519279570988) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 8264925063722461151272) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 936833943771676680) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 8560117987306438590472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 8560226080294565445652) (lf 2617319431)) (node (lf 11745468587) (lf 112163272949836) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 7896125292435443646508) (lf 128107668971721) (lf 128107668971721)) (node (lf 1108016365787996326) (lf 1071941933398343700) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 783713206178758790) (lf 3506557) (lf 9076861034940148318264) (lf 783713206178758790)) (node (lf 64324987297813) (lf 7379454319987958022172) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 936849887965347896) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275651919880) (lf 774711505823563816) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953526441) (lf 9371720695450234617886) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 9372081006510169096264) (lf 1827037) (lf 1827037)) (node (lf 1908953) (lf 1071984265065775208) (lf 1908953) (lf 1908953))) (node (node (lf 125906229436549) (lf 864790095440904244) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 100066832859176) (lf 17114325167) (lf 17114325167)) (node (lf 1843417) (lf 1130484879725854732) (lf 1843417) (lf 1843417)) (node (lf 3391773) (lf 9002983960264349253640) (lf 3391773) (lf 3391773)))) (node (node (node (lf 335881) (lf 3408225) (lf 9076734915458884042774) (lf 335881)) (node (lf 130303739076749) (lf 123156241842260) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 98967723868206) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1044920335768289302) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 972891874627551302) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 6715398554930970476572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 9371846809433940754486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798452) (lf 936856485035114564) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85837127663780156267462668) (lf 963877533915988008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 864777995511398430) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 16912449620) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347548) (lf 7969624018563054534664) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127004935774343) (lf 1135014320561684532) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 918826688598081576) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1130522263121756172) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 972854491232124940) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286727) (lf 3244337) (lf 9076861010750892507148) (lf 286727)) (node (lf 8486322024707362447522) (lf 900827140072210486) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 11274977320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1071941932861472780) (lf 1990851) (lf 1990851))) (node (node (lf 92368171745412) (lf 3539297) (lf 7674593222366639472676) (lf 92368171745412)) (node (lf 8707709974640019669132) (lf 1597524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 9297978763947629002798) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 1130534358420930582) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704491029) (lf 819740898585133084) (lf 1044953867785797702) (lf 5704491029)) (node (lf 31339772698647) (lf 7379508363183486566428) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1135007169977679926) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 1130531062973005892) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607389) (lf 13087604776) (lf 14832607389) (lf 14832607389)) (node (lf 2056371) (lf 109961766567966) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 138552827412566) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 7969633025762309292040) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3375425) (lf 8560027918612425900046) (lf 1335443)) (node (lf 2751766537) (lf 105564055699520) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453701) (lf 6715425585324827770924) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 972862741193359374) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020136461) (lf 3309933) (lf 9076734923155465437220) (lf 3020136461)) (node (lf 1071952929991475342) (lf 15033172035) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 1144009971320127534) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 1062939682415673380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838725143) (lf 1144003926019784732) (lf 9076897092324469669996) (lf 5838725143)) (node (lf 135801968320663) (lf 109961632350236) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568621101206) (lf 963875879145603136) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577781975) (lf 129752774836294) (lf 16577781975) (lf 16577781975))) (node (node (lf 123158188507292) (lf 963864884029186092) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559213) (lf 7084324435803647606824) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 738675560167014408) (lf 8523604055) (lf 8523604055)) (node (lf 17114603713) (lf 7674584199774221926408) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 8560027921910960783380) (lf 11074084997)) (node (lf 128105521160357) (lf 918844288233209928) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 9371765739143089799212) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 1130511268542185492) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828892453707908) (lf 3277175) (lf 7674728341350577111096) (lf 918828892453707908)) (node (lf 12282405043) (lf 6198817663272125448220) (lf 12282405043) (lf 12282405043)) (node (lf 130856783577230) (lf 7896107282434980642868) (lf 130856783577230) (lf 130856783577230)) (node (lf 1648378493627318318) (lf 1044926383417786406) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1543675913) (lf 1008893184392585246) (lf 1543675913) (lf 1543675913)) (node (lf 4362543145) (lf 6715371534432717832222) (lf 4362543145) (lf 4362543145)) (node (lf 15101272265) (lf 1008916274136907848) (lf 15101272265) (lf 15101272265)) (node (lf 2023641) (lf 1130538760359821392) (lf 2023641) (lf 2023641))) (node (node (lf 88255274414891845003001860) (lf 95668451049518) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 7084360464600666636328) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 1130531058946473992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 8560172030501967134728) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 9076536757075279380502) (lf 2617434119)) (node (lf 15771984011) (lf 1008918479804039244) (lf 15771984011) (lf 15771984011)) (node (lf 972891882211803272) (lf 1144008871808499756) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13282128667113555558440) (lf 738675561106538518) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 663567) (lf 3441023) (lf 1107993268392083524) (lf 663567)) (node (lf 99517816152213) (lf 9297915703657241051164) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309182611) (lf 7379562420672666271798) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 1130531062167699512) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 819747502097350696) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 95668115193886) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 117661435084876) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 1071986464089030764) (lf 2056315) (lf 2056315))) (node (node (lf 8412526040113556504708) (lf 107214463991860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581247) (lf 864783493069537320) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 747682759690207244) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 7969633027961332547596) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 6051207674188580175886) (lf 1106053)) (node (lf 1384489) (lf 963877534855512118) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 9371909852132142661672) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 698139315632504846) (lf 1876069) (lf 1876069))) (node (node (lf 109962438189190) (lf 3260771) (lf 8560118002699601379364) (lf 109962438189190)) (node (lf 3154436111) (lf 139648916504660) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 8265006131814288850990) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130494776941264932) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 900827138327379996) (lf 8560262142076933308496) (lf 99516339626131)) (node (lf 65424633258007) (lf 7379517370382741323804) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 9371954895824997842998) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 1130534361507938372) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960982613777399830) (lf 783720896249823267) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 1008893184392724510) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 139654889193596) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 6789068426640514777096) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 872488965) (lf 3522881) (lf 7674674275065304383502) (lf 872488965)) (node (lf 57727112224777) (lf 1008911880586788928) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852103) (lf 810742496564248620) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1130533258372415502) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3244399) (lf 882796791127900198) (lf 95118293049483)) (node (lf 385069) (lf 1144037459110920259) (lf 385069) (lf 385069)) (node (lf 8707854109071898132620) (lf 139649654702126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1130537657895387172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 810734798842003486) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 112160655638556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 1144019866924777536) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421687) (lf 138005084799046) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 11543085091) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 94569274638376) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 828747552714588168) (lf 1843423) (lf 1843423)) (node (lf 1843393) (lf 7674593206973476683784) (lf 1843393) (lf 1843393)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 9002758786880050085908) (lf 13221601413)) (node (lf 1044936279962468516) (lf 13422362659) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135164195684672269221896) (lf 105564659515436) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 1130517865612050452) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911371) (lf 3187075) (lf 972878680487936056) (lf 96217938911371)) (node (lf 16308953267) (lf 9297870667660967264284) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 918833285667848244) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 1071947981182058534) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972877321) (lf 13087522846) (lf 5972877321) (lf 5972877321)) (node (lf 12416639157) (lf 7895963155152276619294) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 117661166649416) (lf 1007709) (lf 1007709)) (node (lf 16577667257) (lf 1130533263338471512) (lf 16577667257) (lf 16577667257))) (node (node (lf 125905692598437) (lf 11677491246) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 98967321215016) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 1130534357481406472) (lf 15101321425) (lf 15101321425)) (node (lf 3391763) (lf 1044909887320539144) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 7969822184643240591382) (lf 10134560903)) (node (lf 3020201997) (lf 1135019264605519939) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443753096) (lf 9298167914032467279916) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257833) (lf 828747553654112278) (lf 15638257833) (lf 15638257833))) (node (node (lf 663561) (lf 734173611149213724) (lf 8781587035567761784900) (lf 663561)) (node (lf 134702591025317) (lf 7379472334386467536924) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 105565330604086) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415221) (lf 1130534360702631992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302683) (lf 900812289282998307) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 98966650126366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 139651667968076) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 1108015261108060268) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 1008905283517022260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 7527172394363048755240) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 882790748511567884) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 7674584201973245181964) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 7969669057857863204878) (lf 1597573)) (node (lf 57727112241189) (lf 13087719478) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9372080988917983051816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 747682759824424974) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3228009) (lf 7969876235535350530084) (lf 9597722763)) (node (lf 96218744414351) (lf 14362001475) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 900815588623450158) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 1130511269615927332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 98966516703378) (lf 107212853379100) (lf 9003056057440805912656) (lf 98966516703378)) (node (lf 93696104703966975552176150) (lf 9297978754052024352796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 8265042170506912530496) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975162423) (lf 1130538759554515012) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12819095695) (lf 810742495423397932) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 117658348077086) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 698134917183275016) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 6789077433839769534472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 7969930266636251168782) (lf 1409392645)) (node (lf 57728185999369) (lf 12886237248) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 9297969755648862617644) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 1130538755930636302) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 3482023) (lf 972868784883286054) (lf 112710479093893)) (node (lf 368681) (lf 16913031292) (lf 368681) (lf 368681)) (node (lf 16040845521) (lf 819754093865517108) (lf 16040845521) (lf 16040845521)) (node (lf 1067481769849749676) (lf 882796796832153638) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782210711) (lf 900806791725080606) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 1144000075715477532) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 9371909865326282195008) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 1130522267685158992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 1135001672419401772) (lf 1368227) (lf 1368227)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 74771488530440) (lf 14967038111) (lf 14967038111)) (node (lf 3219847) (lf 828737102924939272) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 9002839851673342902292) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 1135017070347386952) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 900814489111822380) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1130531059751780372) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3416479) (lf 8560226100085774745656) (lf 10671480967)) (node (lf 31339638464533) (lf 6641584557038233780252) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 12080283700) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 882806692436803640) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5973155861) (lf 1144003926154002462) (lf 5973155861) (lf 5973155861)) (node (lf 106115288703145) (lf 6641602572536254922782) (lf 106115288703145) (lf 106115288703145)) (node (lf 778267) (lf 9371954905720602493000) (lf 778267) (lf 778267)) (node (lf 16443580633) (lf 1130538760896692312) (lf 16443580633) (lf 16443580633))) (node (node (lf 99517413499013) (lf 1144021519413788718) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 7527091329569755938856) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 1130538755527983112) (lf 1843421) (lf 1843421)) (node (lf 3424537) (lf 8707800026287440527368) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 972859988790263830) (lf 11208417415)) (node (lf 95119232770189) (lf 117658683621460) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328511995280900106) (lf 9372080991117006307372) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108474212521) (lf 137998776188950) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 9002983993249698086980) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 94568469331996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 107756837699611) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 92369916166184) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 9371765731446508404766) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1135024762163740756) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 5239505895649074839560) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 13087703092) (lf 127005338443943) (lf 127005338443943)) (node (lf 680003) (lf 109962437656616) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 936833944040112140) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 7674674273965792755724) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 7231862345302922264590) (lf 1597575)) (node (lf 31338833174537) (lf 1144014369366499382) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 783720898799976492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564549) (lf 1130511268139532302) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3506539) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 131403384938639) (lf 1135024766928781398) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 918829987132964910) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590604) (lf 1130522264732368932) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1237015) (lf 10469531676) (lf 9076861048134287851600) (lf 1237015)) (node (lf 135802102669479) (lf 105563585773596) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 7896125303430559924288) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577880279) (lf 118757658394694) (lf 16577880279) (lf 16577880279))) (node (node (lf 15101075615) (lf 918828892922937388) (lf 15101075615) (lf 15101075615)) (node (lf 8389107757) (lf 139648580960286) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 698139315229851656) (lf 1826911) (lf 1826911)) (node (lf 17114833121) (lf 7969669054559328321544) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 7674521155976508391444) (lf 4630683653)) (node (lf 101716168335497) (lf 1135012667535679552) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 7527091331768779194412) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1130494775867523092) (lf 7986815079) (lf 7986815079))) (node (node (lf 918820095354028164) (lf 3162487) (lf 9002947947960004640806) (lf 918820095354028164)) (node (lf 1466419) (lf 17047249022) (lf 1466419) (lf 1466419)) (node (lf 130856783577290) (lf 9371765743541136310324) (lf 130856783577290) (lf 130856783577290)) (node (lf 1957999) (lf 936839992360697894) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851410) (lf 86867056287774) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543159) (lf 138548935098396) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 9372081002112122585152) (lf 6510288969) (lf 6510288969)) (node (lf 16577896681) (lf 1130533262801600592) (lf 16577896681) (lf 16577896681))) (node (node (lf 29140078370853) (lf 810743601377476654) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 95668786282536) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1130517864806744072) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 8707691939896383438856) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 9002983966861419020308) (lf 4764803079)) (node (lf 11611234443) (lf 963882476215304259) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 112161729380396) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 1098963531162615828) (lf 1908841) (lf 1908841))) (node (node (lf 1006739465) (lf 3539325) (lf 936856480001867844) (lf 1006739465)) (node (lf 93089501971846011145191444) (lf 7527028272577902870556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 9298167918430513791028) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 1130517868027969592) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056277933637652) (lf 783718705078321192) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 864792845495992488) (lf 6641611579735509680158) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810643) (lf 963882476215369804) (lf 1810643) (lf 1810643)) (node (lf 1908921) (lf 1130534363923857512) (lf 1908921) (lf 1908921))) (node (node (lf 6641602578041397330052) (lf 864790088998453300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9297978760649094119464) (lf 17114325151) (lf 17114325151)) (node (lf 1843409) (lf 698140415009931276) (lf 1843409) (lf 1843409)) (node (lf 3440925) (lf 9076770936559321677832) (lf 3440925) (lf 3440925)))) (node (node (node (lf 598025) (lf 3440993) (lf 8707908120375079010326) (lf 598025)) (node (lf 846771849111306380) (lf 123151745450051) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1925323) (lf 7084369475098456277038) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 1130531059885998102) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 810737553593761820) (lf 1044949469739221062) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 783712102706954268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 918834385179476022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724904574675183108148) (lf 1130517868833275972) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10537312397) (lf 1008898681950724136) (lf 10537312397) (lf 10537312397)) (node (lf 1564827) (lf 105563719991326) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 17046683732) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 5460875831733246869512) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 1144013272338382900) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 112161460944936) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1044920335097200652) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 7969930265536739541004) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p36650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210c41c871ca5834a0c9389217835e485a95fc67f0d454af61788116a57705fc05f52b982fe068a95bc3f30622494c9479271a4e2210a95ac4a7082d4ace0a6815320c64a1c8225289a5122012939d27321194ac632386c6a55f191c90852ad82fe012c05f45278a4e2012955c05f25054a6694c909ea553209446548c991a2222c2f6483990f22322105c1b704151eee3dd8838917f233c45f52998eba42740ac9298a54f20fc909528d8c524a32952c75121494a8e0d7805d242f193490b52a18d0e1ada94fc31f04154a761f8803508114a6e281830302814a361fc928ca5331d7c84652978e8a429a94ac7dd0fd14a4e132838ca52300d492f528d80a64a32947c1af0c9e07ba8ddc65523754a3622b8418a517064c8115289904a2114909528782fe4a1602580c6a5070fcc32585050841492e1078275210e418c84c908d060e492c402882511961d1c853850f25031b6c38e489d913a201289cc00f003e44e293fc00f24fb006c08a527b82aa411293cc129084149de0bf81aaa4eb45e441f5273829a418a938c879100549be30086d6a4db184433345198a32145c2bc526ba4ca199a934c66724cf4844932d1e51125498e0bf8114a4c30a440f6525f87e2187c27784088a4f209442292108a4b14942b385268dbb1b74319860ca4bb13c4204525b8c6647c292cc3f92271495e025817f243d4956188924a913b209444e8662a4a7192c2878420866301bc046432f865e0dec1985251808648ba8edc1ad23b5492e0d7924aa49f05040098088a49b004c007813aa497190c03381eea493092c180c463011d0bf6180837305f9491e2d9851e828716dc291413f8286006c09f5245836a01340ef46bd88f2130235cc0f5022517c635e85f10d71027e26384bf013e0372921c6410ccd490631b81e6a47f025c05e523d8156400a91dc3d5065148e607a813ca46f17bc2f886d6a2c718bc8b15235919e20f490842758c82190c85a41c5835a00e413a81c4a46703d408c5231812e0372917c097018148b60db820d8cb60832915c3d122f920861b78831104148a627285b70a3d489e18a88e71027233440952258ee20e32911c3f90c6e106a910c2810512097c05f521f812e02fa90ec17302da02fa90dc8d1117148660dc825f00551e663cc86d6a42f0c240f75215803a1832909c64f24230fcc20f520f87e601ac210520d8fee22ee45888baa4170b1c1c6520980a60452903c1b70cb21832902c5af0981480e03691d6912f225c403c8c5100d480633291ff83da47f64178892a3f7112c2188dbaa3f3097415151f79de20b5c73051f589f22364431c8cd10c547ce36a80dd098147c61fc845923df012420c48d5835a00e430b81c88f7f23543df91ed90fa17128f5c39307c547a62c0877c880f0fc420351e787e610728f2c8cf1079478e2b2857709552f561848bd4a3c306b40e251df80de02223bec7690ef947761f88615087a101a8edc2d70c2e00f40e351d98c2a110433351d784ba027406e40c781ea0452061c0c30022031a8eac167078a04940c751d3873e1a743c051d19106221441651cf8afa14e42e051cd8a2a04763e087ea822f045c009811c812306d4023863505de09140f2408f8122003c04751cb80de023a8e4c05308291ede27285208f6b00343db87b4a38f14742bc51c58b8e1e548e1c8e110f5470643f87d7919a1f5a8dfc3dd0f3546f6315823d0cf546ee0db831d0482082a8dcc63d0cd146de30b81c4a36b027414b80dca32b06a42ca81a2801300240009194a3670b3c1c651b1858e0caa8d6c193235a03728d7c053023146b6010813ca357233c449486d82da21b28d4c0f502811e6e3b8879a902f22c440b51a387f2468a8d3c3f9036a015401551a58bfa17bc8d1c41b09aa106245ec25d04fd22ae46788aa8f771eec45e51a19c6638c42bc519f8fe622528cec63700aa105a8cdc879107146660c9813b004203723f9c8d10fe5465e07b838c8ff703d402882f502311ef63de87fa814305cc05051958c2a199c8b2840890db15e41bc81888fcf21b43f351938b2211e426b84aaa32307340155181a3021f9a8c7c6bf05511f1e3f387c710f6171a8c6c6310d6d462e3b8820d0cb2196c3cd51898cb6082a8c3c1b70419461607d813aa30703d409d518191c621ea8bfc0db22fb0974154517b833a2e2a452c8c5114945e64688834906f22944628836a2ef21ec433c8e310cd45d63ee887ca2e744d443e486d91c6234a435c88510d91f063e0886aa2e320e443c87f8a2df165c258516d874e45528b5c67908dd45a640688cd0fbd459e3339165906a234444a51638d0e1ad28b0c80d119a23628afc25d054945763e188dca2b7028c34a9154a2b30e0c1565157837206ec1c6515584ba0a128a9c2b918b145463b783b50d621e1a89dc7692275453e89e83e2a29b20a43eec8d70fb9452e0e59149875a09fa405c8d71015451e1fd83fd0af1451626f8514a2870b1c8a0c25d075a0e3289fc1650b1e05e289ed135105144ee2c7877ea27318cc20c48898fe220be46787fc8f8b1f1441747b38f6622242f6513781ea00aa89ac8d711a944ce413913191c61f9a897c8e90fdb22143f648e191c62382896c3ad05011f8e2f68893119e22223e1c7c30fc5172e0b28583072605e22e4c5cb0a961722895c693071215e2894c47f097d) (ReplayFast.packedGroup 6 0x183c84a83f923dd48067d390632402472a925c013027948068319099081201ac8438fa700de493c0f98fa720c642642048065204601bc8d651ab8db61bfa144c441261107be32181af260a07ba141c28306ea0a228a1c5610989418e204906300d24262853c44124b942963218662a14700fc92e508d82fe044c01080bca08b087490048cf8d0e1aca3fec20f010d107e32090a32356490a204c4c72132107c84e843508120874853904502ae42343fe88cf11264aa43aa90a48ffb107c84e8409098e08743fe9063213210d40d7864107e64a2a853cfa70812131c10e87fd20c601bc84c8641083e427421a80f52146233c44986688ffb131c84c841f213a10d420481510ffa4adc8468613214e1d0c852441f8ec2107a41ec62f25691ff60d7864107e6490c44988cf0ffa20f493c81eea1430f548a1441f881207a484c8fa7098e423420f84250856425402490a1208a05248ef9062a1433e9c92d90a5098e4c5c925808e8813131c84c8fa7210e01c420484251fdf10ac94b909488133e9c8438071081241140228fef047e021a7f7d045211a107c84e81512142418a20fd2d7211a131c20f9098917303d498c483585aa0462204cfa7210e01c42638409047e22e441f88d1106a1d8484e92cd1fde00dc92e90952567012404348b99f4e2094853823f00e2131c84c864107e61084929850320c60c7498644099f4e01c484c908d0292055c831909d11724624193851b081204fc84a819308b24acc81148b9a14e4234263823302ae427426390990c820fcc7d387530bba429416d92a90db6225444988d1119e22e441e92ef0842425428184590a912096038823f253120164128804a54b08cc332526d84424a928dcc3db0351428e0d783f30ffa20f40f7929b08414286846909d213203d498d884310f2226c26384350c8208cc8ec9243255249b48dc90950c1e429485090a307f21a1c8d78701240d4c6e7d38071098e10d432083f308424a0c28190a726330c9c0a05317808a477a98ac47d095d107e32083f30466107a96bcfa7098e183c30a92d6a3ff08740d791b9052247fa989c479095d4c460368088a40306bc1489200a61f1a1c89445278c82149a945c7fd107a07bc0f6842106060a3c281928aa61b3e9c985c1410026021a984c03f23b2459492e53078442485c982d1fd0ccd46260db832723111026107803f098e185432083f30cce22544688835081213dc3a090a4a60715bc29453018b764bfe23c84bea53306dc94c528ba51604fa97ec87d10c3235c430525d87e2185492e52f187e64bc297dc47f0d654be607c8578a5ef0fc420452c9835e07ba952c1af0c864b2220fc41f2485083603b81b7064e083293dc64124213e9e7d392a524f6140c84c84c7089a08d41f9864100be1084421887902b2053c0aa889b211a418c82280f52552429417880e91fde012c97ac17f02254ba6069802aa4f7131c7d392a50a56197c23692e924f609442638235089a2fcc2988bf0a4f749ec0a7906300ee0c748d452f18a0e1082930c1af24c14bb630a863d0cc94a9684e8fa7098e08d484c843925d21d6c85292a525514ba67d3908d02a63e9c846814d20c6411494380e91fdd4aa63099242a54b017c2638439253f1904933441f9126233c41e841ea533196c94f51c5a2ca490a8dfc6d5237d222e36385ed115a2344445509f843e017495448cb8b464712263d09f21320fcc263805925323e9c037807120c6421c32788cb211a1d8c3a68759213a429c852850706224a92465d2991f4e4ba4465909ca5d3131c94c8fa700e2421c0379063060e4264327805907e6427c3a58757214e429428792a58db61c7497488c69197131c037815120c5228e1f081a29073234445144c7a13220e4212909f098e1d8c97644c7a1324bc441c909d0852425484f8425086e3e9c84684c7210e01ac327821925ea429c2828309242e201441288cb0e3a1b6c95252f58e8a427a979c4790af1131e02482430119130e2618569098d4bc63ae909ea5df187c27b86fea5db427421b84291f4e425412592eb80920232974c8b11082108a457c8c5115d4b9e139861b091e4afa972c42501114b8e022808c916b1b1c402882511694b860c9813ca56703849658feea52f0124044481991c620641b752738cea183241cd29700b2427c84c9273256601bc0389063210e193c3b1874d0eb2427485390a50a0e4a0c36d831110714b5e8f89094a5674a5c7d392b300e6039481152b3a0c63e9c0a39045001e006c07492b2a4e7426402c908d24e601bc038906325ae421c83184630e96429c95b92df841e023a959d2631fdd49ce7d3908d24e601cc81180df25663fba96ec62525414b6e183928ea5b3011404452a98c9a485c36d871d25522012969c72b065d4a5e94c8fa7213e1d7c84692970cf24b4a94bd099211a4b6484e92dd210e4b6c84692d9213a083c94b92c180d64b0296ed09d04864b6e046804502ae411296cc3f30e961d5c85390a50db64b64046820f0486421c944c06b2512485a96cc02d0092011484a90450c3e0b6c27b84090f761bfa96bc15121394b56395852488330fe420c52d388c642740ab904525a3011404352cf8ade15a428f52a7906a234403592a6a59b010c04352cb80860222964c30703dd4b1e0c992c589824b0e2b7851ea56b0fe402792b49073)) (q (ReplayFast.packedGroup 6 0x21f2845c6412422479444986610bc21854119908aa68f129c20d53458cb608229a1c17f05f94d0614c838ca67f0994306533d8ace15bc262533ba2ca178299cc8950cc14cde2b6857709814cd632090298c2a49a280dc5f90d653fbe2dd81989083459433046699fd6109492e901b2042193c334902508c61164813901f043a19ae98e92408cd34974335840901da3f8c8e4900f20363fac810864f1fde109428384211082211442888050cd2409c99a902920394cd610c88728cd33fac212925d2036102433590210c9e3fbc0768fe32392403c283842123ca224c10e8668a66716fc0d451dd89124772814d0290eb240aa998c47909514cbe1ec838ca65b16fc0d2532b80de021a994c6110cc14c9e317841aa64b05d40d5532380ce49b2335cfeb0cf219aa990c157201119ae204866b01ce409a335c66b1fd54b5e3328893105e492a335c20f084a19ac80d9021210b4c742f0466b8cd6421403292d68cd7492c417866aa63f05fc08b531d91264ade8f291b4a5031b8c2744feb88123fac92e80712596488e0768fe2a3ff184c333502d807647fa814c74d205a0c449404feba4ba40a4810901b1fd6403c911808f041e092c95b531b8c3e4bda814d25d2036488c81384092042087432191b501da47947f188932482199480f8611107a40a298cc12908414ade95b901ca60f16ec1eb8198a4a70a3c0f65223811e3fac92e900f08124c1c9119253251a4024125814920394c36121808ea613093c047530788124974812842f20414b6e0938422a5af190490892650bc14ade1839200a56b0b2408052af84864aae038808aa5530b34080508da11a423c10e9082a4eb49d421052a588f212aa335c8930bc319ac2f08668a51f224c330528b8c5e4c4a93cc5bd033149c623e80a0a4d73a6474d8578a0cf0c1c18490669fd73fac0474fed8c4a19ea7f5cfeb0486477c107806f00260504181926b008610247f6920101ce406a7f6cfed204149ae7f591df009210243ae88e2a4a74084213901e9fd7023c8ef8043009200b4204820f1fd6497481390211fc6407c3209252a4bb039c2044fed81c63fb2929d1ff242745949204feba426038c7f8843d1fd5493e9208615007e22548bc92f6a497018c147864303d9490630a8664a447409c2189020a427409c21e901ea40346d493891bea3ff122c8ee51db80ca44aa8e9d09f236946de3178416a35b33e419d8ccaa3331904334889323ca48448f38065204a1414816474b8cea1d2c3ab86e90c19462e2b3856f098144ae8da864f051e427a851c3030e75427e4229093900a07b2846c23304324222822c6590411238e471909b084e425a471c43b085e424a468c55d11a1235e2d786bc91a3158426048cd80e6493a463c04b2119231632190449173184495248b78c8647fa458c643260d227e02a9222912301cc8cc488f80e646b2446c1b7231522163ba912a898f0fe4263488380ee22e243cc309213d1b761fc86dc90ef01ac95b487587e6494a439c06b25b521c60d691b690bb1da48e9417982ca05e20c8c16703211e0e3b48782838706b40e141c9835a07220e0c1ad0381071e0d681c682f705940bd417d82ca05f20bbc16502ed10161f8840488170fc4205418f82ce063a0c6c167031907c60d781f088430fcc21041ed835e07b20f5c1af03d51e463b587908f2f1dac3cb47938ed61e4a3c7c76b0f1d1dfe3b4877e88470fcc21147818ed21e023cac76b0f2920c622090a28fdf20c43f747e590621f923dcc8850f712166442888290af221442c47d9910a1f623e7c8790f9d003643c800c908721e44214855916e215a425c8b710952036466880c903b235c40e47cb91ae1f2a3e4c8d70f91214e46b8854903f238c40f40f391c603ca04ac8e30129203e471880e89c322c427043a391620e8a162c8b10589214645888c69037231440d480991a22022342c89f0d0917b644885ec909f223c2f6484d911a17b22adc8770ab5208e43a855a903f21c42ad481d90e6156a270c85d09c111de42884769037213c23b4809909a11da3e7c85308ed0e8e41183a286df207c1b747cd903a0dba3e5c81b06dd0b1640482c481e71f3407947c98f9e03ca04ac7c901291ee63e58094801b1ee400651cb80ca4aba8e4c06f259946fe035928ea37b10dc95551bb836a49020e2c61d038946d60359212a33b08b48ed518987f247228a8c655237944ee03a91b4820305c408046e98ee61ba2134c1b904d108260db8208840f06dc103418982da06220f3c1b503cd07960da81e483c306d40f041e3836a078a102c1b7040910561fc841488370fe420d46938eea1a4a169c1bb05a513a61fe84e883bf06d40ef419982de06623c3c76f0f0d42761d0913a882f0fe420b441387f2104a84cc077231142562dc91bea10f01dc8dd506387f24672811c59722a13fbe032806b2035131e2508416883b0e0c1be832a881310247d3906300de107410784c70cbe472c04380490a8a119220ecfef084a42641f984c70c821024281841d108621e444d866888134264204806520463e9c831806f210e064c9258086a10f4264204806b210e01948118fa720c601bc0c991ad03e604fa7f7d2010a0642647d3906300de131c84a909d25ae3fbc8f7c64107e649ac20e50958a063e9c84c84c70c820fcc21a841d108621e444d924323b2) (q (ReplayFast.packedGroup 6 0x233410d90c2a03f01841188fe0919b083c0308fe1046a448c315908703ca42041768067828e4182030c061203e019c466820f08c6448c10e90c3205701c4966501fa5be233688680670086018480f90dd119a190432791232186118c12592aa919b018480f90dd119a492489148cd80ce010c0309213119a01c403690c32076492c417889326ea447c22f902b085643ec96bc4a1082940ae90988cd00e2430c03692d72075233603380430112484c030842508be116488f90fb26ea40ac9b7889280cf4dcc107901f21ba08fc86188cd2102019c12591230c8609148549007007209bc43887f1105e494c81d81ed052244943f98895242644349ad9375886219929b9c06126e64acc88f537381da401a466d00700c2233422f9372919b401c047901f21ba083c122824b047e42a489190c30c2e190c9b187f1105e492c81d88cd26e703b488f48cd80c2117c466910ca2cf459c203537188be4b2a9b7d2b7218540ae21e8feb200e010c920889323ca01c48159210a6c700e413791e0a03f407c9b19122a4b700fc16b81c6919b01ac0378089005a011c02190a9200e09bc8f087f1105e47948df8303119a140c211522380ce0c1c964501fa03e4432909c0610c2a184c87d925b224d407e80f90c30c860864030806b242643ec92d8459224e184c44e9222a427407c861806b0c86086430a842b24d1407e030807126c6448c1199213084a117c22c910d223e43ec320901f200e010c99a902b80ca40ec8158087047642a29b2c42b00d24cd2909d213047642a49b282d720c24dae03892d8a6cb4d8c891823326ca01c40445213a42601c4971906126d60b6c16b91272152011c9b6c63503c94dae0389363224608cc04693658092011c87d936521514d8e3ae8060a427018490993630eae448a9b1c0612426496c87d82d500e208cc9b2936321514d9630a93692219484e16a8071066a449c9b290a905fa089431092d10486448c90992d8a6d3010421581c7233e490a909c061084a116488690fb248601049098894a6cb01c49b1c0470476021a9afc2c707aa0cb29a5c55d0a454b962f781e2a5370eb48aa51998c56078a842c21d24a647f48ec48358082188c9b382d710761ef40e34061a2420184886919926be42a441a802d0092011402190fb20c2401c21484f104de49b241ac06100de4b948908061221a4d7c41a9123215201bc94d862321094a6e41a912321524664037936526c64a6c87d80f5008241849b3883b0f7a071c16b934b010d4d9641a912321520b549b2536789e24bda9b2d19900de021c044824308b6430c87d8041038e4adc3f8529ba33201bc9b287ff107e021c12190c300d6193c8df929b08414d96037917926ca421684290faa6cb010497b84f1023241829b1c06f210b116c0444835a152466432084350c2e4d8c84290dd0cce225444987f323ca467483080f5106a071c0009210a6c700b40248045008643ec830900709e209bc84f5085a65608fc84290c2a6c34c74332535fa21a0184890935f2246011c99590850476430a842c435233242129afc04700c209249955199841e46648549275808e4caa8ccc2290422089489190c3214f421c86e509f845211049364061a21a42048cc903b00c2429c80380432242141c93a909f218601c4957808b2246083c11d8641086a42a4210861726bd427e283806100860a3c327909f22464d84422880525be494a9b0c50708424d4c2149359a23e43ec31484c6a13f193c21a821d213e108293ad0810a0e40ec030842524ea448c3208421108a20149ac90c3043a494a9acc4252102141c81d806124ea448c32084211086226c41f917900e24d6488f845521f620c483092d1041e47629acc0e7207549d681d846101ce447a8ccd0a7200e010c036808721024484107927521524d6421291992186090c8918617221a01a4283864108424d7e9329242a333109488692752152083c3279199256e092c449912326bb185c332535b8976447a9acd0a7200e01b496553538a0e10bc2105275848a4662853d0812242038481d90a724e94c860238088a4eb01b4990526d8c4647848b892f6a14f038481d806d210244849a9842501da447c936846125a2443487d912320c201a4283803b0c8249d48535353a242083c212908126a6430c0a890dd048a092c8549123007209bc30b864326af21c49aac7f3112a19929a9c23f23314d4632a862b269f082c10481e52142078a9a6c63703c94d2e12590dca6430224022814b20c14bc61be8284a567117c047526d80921154045525d8c6e078a911d29724da01bc84052138fe6071a8ccc15121b9422e0238086a08b01b4959502b8082185c332889522f21fcc20391e1090609ac9285027808220d40e348118c86088c0f644b390220c52256c4ad0ac212ca812c64f00d6408614891d2a03f18548e2902ca03b0a7c32c9186a01f0a7c8224feba42640b27f1c3d70659220e39d84e70dca0402334d25d2042497433480710812220c04380432445220e92e86691fd610941078243047e409c32085e1112647947f190252012220c807500980d24bc2441d025084a220c8cc4fe39fd6497433484090486409c22c901f084a08fc10785e1112647947f1900f00d2422a7f1c0ed1fc61904212921100124a1c80484f70ea640aa441d01d11064c829a4c5c5103a) (ReplayFast.packedGroup 6 0x378c1478271132150861bb8389050a233413989b0a83f50340b88173283e09cc4da9420a83b05c40b9941ca83f083ca115235919a0ddc1c48285281a15dc2b284bb095e48d4107941f2847379c108821d1bc646646ff541f82e205cc139941525be12348d38ebf0422102291ac4bb02e205cca0f8273282a4b7c24683f9234e3afc78c802b0812193c03585f7038a105c3f884252469507e25d817102e6507c6f18271282a4b7c1fc9421936200aaa0fc4bb02e205cc0da91a700564b7c536541d83c606d42fa802aa8370efc1f1541582e205cc4cf89a100554b7e96f848d091237ba96fcdf7091e3bf247bc8f70422089c6d548f79d1a086c6d348cd86ee0e24142817102e623340158e03036a3a9c137816d11ee4b7c054899ea5bf380c2bb8565095e12ec0708e2ca4a73c9c327806b24a523361bb8389050a50347658e030aee15941fc84b11e123c9c01d864f00d62334753826f0c4608444d091e109161fc479e882f24a7494c25d8e2c919b17d40f188cd1eb20924a0b48cd841e3b2c793806b0c9e0fe4784842b25be01ac327817302de200c92581ed119a38b2a06c57702e215940b981b700560fe42fa84b1282a380ca068ea703c6506611d941781d23722a06c16d04de5032a0ac5650aee0fe4258940f2815504e1149356a82305646fd540f84e226d2a05c5f502da502c139940d934202a447d540b82e205b46f181e3047208ec6f58d9702a604546ed499182e205cc4c98991005550261388de2a80f05cc0b891a71bde011c0288d971bb6111492784f71c1218d40a98deb04720782a02c1270319078617781e0a80702b40bd540187fa14829ffc3bb06260f8c409882a8d1b1dd43468578a7fb06e40db82a2a7f7160c9c753f9825e04d401553f78b461dac0b2858310394fd613182a8a7e70fe41fd84a88e131c0c384860c9a6f16842d18d36a7e3160c9ef53ef8b064f7c8ba85c4a7db160c9ef91750b8d4fae319925908324fa605b81888ad315bc2b48522a7cf06449f2d1810b894f8e4709131079a4f1c0c886bf019213229f0c5b3260613229efc39d014e05ea9eec47909614f6e8758fd5085a43fa9ecc4df0a6213f29ebc63503cd4f562d984c885571b54153c2ab06fa0a9a9cbc723212921762bf939710b94f4e0f9832ea7a31c3419553cf83e64f3620e82a4a797196c10353c989ca04029dfc075040923669df88d8a78f0f342d58794a7371204050478382064e6a0bec39d02fa1bdc3f288df0f0549be2fd926ea78b03248c747838d3a162c3c153c38b1621729e0c6f722c14efe43184fca77b047c28a53bb83fe48ea9dcc3c10f254ede1cd86f70efd21ae4358514a76b072c16482f6a767072c17b53b1858e0bea9d7c569095d4eb63178418a7571c3408f832ea75307e41945161873645843bf53a790261faa9d2c659040d4e8e470879490cb1f9443253a184fe18c40f2539f8742163c34a8780a73b072c17c539b8dd60bea9ccc07500554e5e46e88590b814e561e68793225e06429c9c0a327231a54142538f820a05e28b0d16105c14e361c18280a7171c643c95387a70e124a0bec3970b0a02b4085817ca7131f540ad538790aa1f82435c86b11d1236e46d885509291f563ee87d4a70b09fc13086b2a707047c386832ca70307cc151537f8c5607829b1c62326c54de6112931aa6ef18ac02381e2a6bb08949b1531b80824d6c8b8925ea26f01cc89b50218c9e07b280ec0f705a53f86853838c80cf01d480e406180c23f849bc80670976408296bc64326b94aee27b931aa4b718dc22884c6a01f01d480751278c864762892c04d03c5070616b81c0a24701449bb50278c46409a890c00f03c9447e1c686e18dc20b4a886c077063a082a87dc0510c6a0bd40f250c3809e1052854c61726c5429e3478268a0c3185c31e935526c540ee07a82ed023140a631b9028a00f0174930406780c23f8403380e9200d3dbe31b8f6ea05311447b7c0550831231e8b2840680cf231c89180611fc2019c212844b088a447c87d804f25ad019e88680611fc2017c89288c7224618f40338f6f009e40a487d4f6f80c23f847b7903aa04303bc88f4f6f812e01847f08f6f21f6429c88f84a120424aec890815520c1429e03080ef1fc1408622892d6a03f18f49344f6f918e448c30a80611fc2017c892863d00ce49a2463c0611fc203bc88f80e9200e4df487d8035221a407c0338f6f009a012c85490610c46231c9b392f7224213dc3ab9126918f0134854901f106620ec95b87bd118e430a7b7c0611fc203bc88f80e9200e4de4886901f224a191c02f80671ede40848614f718bb615227b7c0611fc24df487d910d203e017c7b88f6f00ea4d4485488c7210348d43f848c78c4601847f08035038e478416a826b118e41840a3925b214e42029bec62908a6131a92cc05324b1131e02784c6a6a308f49a852618c9249829bdc17f247d4de60308fe12077039481d5377848e18ac9b9c2ed03c94d6e16c935aa6df188c203535b8c42071a9acc42d242149b623d8692a4270b1c19650dd89e249b280fc0611fc2407c216804f21f5233614580dc80cf2334909912300c23f8410d8231044e430c86e90a9210e01440339080a5bf210c908521380c208d47f048cd80c23f8446682272151407e0308fe1084a10cc2169358919b01847f0901f21ba)))) (q (q (ReplayFast.packedGroup 6 0x23343fa888505262714579c0ed1b7927161bb8389050a23340e487f5052622144cbc4bb116703846cd4293910a0a4c45988fb82da05bc45448b38092229e0768efc852715942bb8049096201140238273091e229c14980ed1c990a4e24785650aee12c41bb838508be3154724842b1caa1d5c17f8763052522a62ed81a4914f05b4578810718b522160168d970092011c0228def2256378c4428dff0ea2376c6f18def06ee0e1445448858c3608a443887f3112a37cc21592428feb03a40e487f501ca37623fac0ef097637da36cc6d91e32112478f46d9886610dc79a42938aca15dc258837702da1e1c1498c2d15e2318462d86f70216397a149c48f1dae3c4472282db186907264668015002e0ddc1c482850aee15b41bf85650ae6221414982a50db2083c0e48227046a08c445383850ae6378c6ff8deb0c56195494c87f4914f03a40e448a1914e466c20347f58c1a078437441c98db2083c1c4837f05260a942b2856d0aee15cc44288cd002a005c1c281c90fea0ffc4038229044a37146d786550c524a6430687590dd11fd60e48d97071223341bf8293054a1b643fa867f0516265c6d941c9919a011c89585650aee0124258837707120a141bf8293054a1b643fa816d0ada15cc0e488071bde08a41128f051dae209484392491e2a39cc78085230a122bcc0548c5c83930e241bf8293119a011c89585650aee012425880450cfe1b64152828b005a0ddc142856d0ae607246f192e7114222ac363864724d507261078377070a08a411281c9091e37fc6ed8deb0eb222a670482ff09ee0b7461741c98c3619fc0b68af10d46228445388a91156466c3de86c70816072431d86450216082c720831f1cc51fd66e688b3008a08a41128e5d1eba3bb48438e852492052c7a846d98526233401686d90fea201c138861d23c21fc445588fb1b9a012478648fb851619fc36386471b72012477c47f586ee0e24142828b0aee15941ff84b10fea22cc33f88fb1b2e265e97388a111564ac46dc48fb8aca15dc1ff84b1008e44ac6f188b5891e317a459cdcd008e3aaa3fac61b005a05b413891e10fe21fd43fc88ab114a466c4598e071b9a123c0228af1138a102a459c67f0d8e4b9c4cb4807900e01540248da6900f36cc0238e948db30a4c466802d100e44ac36c861d23c21fc4455828b01d2381c33f89970d8d201e149828b02e205cc8d380e91c0e201c33f8df30c8e017c3639211108622ca451c31d2499201e6f7842d1be51b660748de28c9316949f342938c920a4c0b9816f01c21b6406e8d9a8db303a4324c29306ee0e2414288cd0c9223ec89585650ada15dc2b98885005a378c6cb861d044e47843f8882f100e1b648038de68db319fc6f1861d005a089c8f087f3112a1fc40d68015002e0ddc1c288a31bfe195412091871bd622d46f783f1132e1ecc36c860d0c4e382417c82d91869265e3238df2916b37ac6f181ad002a005c1bb838500a618a46ed82f70c1a0b5c36c899718321ecc32286c31c1a1cbc61c48a38c7a199421c8df2900f0ddc1c4828502e605bc91a8ba285270ddc1c48285119a192447d912b1756378c149820f045208446ff88b51bcd0a4e30e802d02da05bc8f087f5100e26446ec829311460af25d5c5650aee233402484b106ee0e24142864911f644ac0b9816f17563b3c0e287f5114a4b9c07080dd1c393b3e024817302de3a542478c1d052603747094bab80923b3c74a848f17553b3e1078049045208445d5848f1e0a22d475b4bab8566307247dd12b0aee15947038eab1d9e501c6e6804909623c342478bab0452084447d540781d2381a767c61d1c0e083c0e287f923363b3c02480e91b993b3e703802d0aee05b42b284b11e1a123c578840b01d2373402289c5820e3972324c8cd06ee0e24142857702e205b42b28173234e011c02884b10c923c347038dcd1cba123c1398af1138a07440828c2c938b2eac10d823511f73b3c7ae88b58caa0822324c5650aee05cc0b891a709622334023837707120a1433f88b511f6365c3248de7041218ec32a8dff046a501a324c21b0c9123ee13989c5091e30741598baa916b0144023817302e2469c01681d1116a23ec4e2c0e91b6523ee139816d091e186c9738c1d15e230b445382912336101c205810b1c7a367c11e84451ca922d6107867f008e365c3248de7047a37fc31e94068c930a44324805d116a07b2466c37707120a142bb817106fe15940b988cd284206d40de91a7283a00ac25888fb138a09cca058e071bce0a9414889d0938b15942bb84b1071205b41bf8e031ece50641528ecb0522271405688fc91f70ddc1c48285284205cc0b881b5005615942bb91a7096205b4a0a88fb283e0ddc1c482850aca15dc0b981712842469c25881b5005606f4466837f28160a94a065421919a0ddc1c4828502e20dfc0b9912b281a0a940db89b50055507e0548e02a81b2644a04c5770ada132291ac29301ba3762895d12b2812380a895c26f04e63a9a4c8c17302de0372466c37707120a142bb817106fe15940b9940d119a48d4151941f2842469ca0e84b11322379c6ec8def1be6018c895842b085a37fc1248d96932309cca128990a8430dfc1bb8389050a503491a82a3119a15dc0b8856502e6508c1399421132200ac1fc84b1284b50542478eb7051e3872a11cde71bb2) (ReplayFast.packedGroup 6 0x15e02b845b118a046c5288f39048619aa528c11b1bee116c4628a51201e3742528c05708b606dc528811b1dfa18546fb820f047e08ec76e840926ba1fcc44a8f191bd710ac3209240823703b408d4de3a2e2101a335d00f266d046e22d88c50236403c335411b80ae116c0db8a511bde0ddc1c2820f048608fc11d8dff1bd6378c21e811b008a02146ed82f705ae332a08dc0410c2a05c40b68df30c824dd444a87f3038e467416a811b1bb5379e3f988950cc531ee023941c88b7116c7128c7a94a305c40b983f9009200aa335c0e71bb1116e73983770712393413f8c7b00ae0724076817102e6379c6f182110cd6478c024802b1c0e37fc22d8a51085e1d746fd4e07842210c498e92d68cd705c40b9866b1bde18bc024802b0c0a1ada335c64f084e409470392dd0cd637fa739c60306ee0e24726827f039217d42bb856507f212ac35b4e4d8aee15b42608c7b02e605c48d380571c4a03b46f78de7084e193c0358173008e05bc06e828b2422211440287fd03d938960768df298f731ec78c4dd181c2389263dcebf1bee015c0e4817302de01ac32780e11c4a03741458c7b081208440f687ff10061fcc4219363236a3bf42128049275931ee327806b02e205cc8d380471dfa1ff40f68803108646d4212842b0116092479c4af385b22e924cbc67b0ebe0932466c6bf097d069e0b6816f034d22ce13f85f08e9b50446f542f18b564e5202bc05705e22bca33ec625070a15cc343860d0eb21d3437442f19ca2015e17880571ce518761188ee480af015c4cb9408835b00bc01a8dee80af05cc1bb838900ae09fc4cb816d06fe05bc06e82a5119a454202bc1ad00ad07863d781a4835b05b40b784d70349015e3af81c90be207840d6899707120dfc02b8f0d0cf9015e1bb838511660be40e481e102e605c431286b70c061814015861d00ad22d611382311d2122ce0e485f102e605c431286b70c06181401581e102da1c144598f0d022e015a459c1c903c206b44cb838906fe19f60b9816f054a037472641e18c4a127c2298412835b265c0e486251b2e07842f886b50cfa17e43a88db31b9a22cc2418db90c8e06b412088b4835b06b411e8f10835b36bc6e8861f00760fc41bb83851b4e0be40d6826f05b24d7461b87f10ff21ecc8cd86ed081522ce1c4837f054a264445941e19b663734312838906fe3b5c7868dab054a0a4463d824703c2448c6e88d9f09ee328a63dcf0d1b560a443c28daf036a36cc6e88f111e2a01440e88d9f09ee0b6c63d4f1582e205cc4e8802a9e230ddc1c2937f283a014417d4f0d86ee0e1432a823d26fe5074105870500a20d3c17d4ed79b9a369c76b8eed844a3bb276bc6251b4e3b5c24186b70cfa188c0d683f126c61fc478687b30c8e36e2786c7851ba21b6c3a28dd4911322240f64ed78c463b5c9ae8eed8ebe36ba76bc62300761fe48cd84071b721d742148dc09d9f3b3c21b842d1e013b3e77c84431e3d3a16019802f1bc539ce6ff80e91b89265e4cb84bb1c99398e1c4837f0dae12ec1514997932e365a72fcbab1c93111421c8ef8975736e42158db285e30bc47288af285e30bc421281c91c92111421c8bab1df139261788425039236e42158db3175718bc5d542f19c920bc47284e5d853e3a32728c0ef01d237da178ce4905e223ec0748dfa9c9b03940748dd89c930bc46e088fb15e72bcc6cb48c58aee15b425f46b980d62312178c17102e60bc435c8d971b66469c6d3822921521fcc44a817302e2469c6d38e098452178235cc6b901d237ba35cc23502e205b40b991a701d2378c30b80330bc222543f981c705aa053c0aa8ddf1bb6014c35c4c6180be1082178c2f1046a318499d80351062497c70480e91bd53826074816d1bb64af4704431f82e205b4028811485e3318430a8d971b5e00ec178820f045208746d38dab063e20c492f8d9f21f6374218fd2991baa18fc42042f185e218f431f86431b9a37546d5831f00ce22ca178c03b0c2a05c40b68667051222546cf91790fe6497c9b18dd11b4e0bc4028811a98c318540b8816d046631843338289112a45e43f981591b2e367c01d936324be369c6e880511c8b0bd408d4e0d912a1782630c64102b236e262ec687240d316e31789c4985b18fc3334bab893e104a578c17102da0452577c62f08a2271624f8416919b13640d248b589aa19ea403c015002e18941c285730d0e1d2c33d461d82da045a0e4c8cd005a0ddc1c482850aee15940e48e030c3a12c478488071b92011c022912b1d4e396445a80ed1e7a118422f8f591e9a13c484f48b59e4e011402380e11c5a22d479e848b084e315245ac38902da0dfc4c884bb054a22d457780a918a922d672c8ea706ee0e14214842b1e9a3d6492482431dd20bdc11282d71749229e47d8f4c910b23ec79e4807839203a470147f582a63ba230ece030092505a149c1551e990726466837707120a142bb856503921fd44428293138a01242588af1116a201c78088a708c23c1430e8ef8916b09cc45a4af18aca01240228577096222141398bab091e316c5788e51185a3922578c16d020e2bc25d5c04904e63c045d592df18aa14f462d4bab8976038470e461d8c3a08a43208435175530b62bb856507fe10a42588c5497574d540e249c5919a07243fa837707120a14442899715e50a4e1bb8389050a)) (q (ReplayFast.packedGroup 6 0x1ba26f7c615080d37263438798993317bc9504c7ba2e61e0245ac49f20c50a4e0e4820f116a0a4c64c831f00ae37bc03a8c7a993308d41138ea298f70a4c2bb856d18f61322149c8b50526083c6cb8dc5063e08a46d34c7b916a083c6f786590c3a443411a82271cfa3a8c318831f00ae003c0f282ed028e395230ec2350c392bc61a7813e916b083c45a8d97063f013418f48b5852622d47768da6916b1d7c45a47378e6e0cca3ddc7bb25dd2716791842d1e090c7e318827d03c50a4e107829300de472402b42939c062bc410783010ffa0c7c2b6857318f614841498dc9193201c41078057044a27147334dc980e2083c2bb856d0aca15cc02b8225138a49aa64cc071041e326402b8225138a3a7264cc17302e201c40db802b0a0e2a62149cc9904320a4a64cc2191cd531ee7378e4102963b82578cc7b063e3b941078af104323b1a63dc31f041e2bc4119821d1d652bc60388af08cfb129490e431f8aee15b418f8c7b00da01c40378e6b043a39f433e84c898f7083c578d2cd00ad271613e8c7a863f0c7c3fec043001e015a18fc31f0ffa229e2bb856d0fe9228e2bb856d00ae1fd603684c0863f083c047808708be11840388af10526087472a814b1e910a4e4e28ec2839305bc7268f3d0fea10941498f0903923a9c0208623063e372422f84611e9a3d6479386411932083c10b822d1d963ba44518e81201220fc8bc88a69c07011457848a391464caa64cc7f51c9a3cf418f8dc91e4e11847ac82931e1207247538623084a47143fa8e4d1e7a0c7c6e4845f1e9a0a4c78481c91d4e188c0208425114f05c40b693671cb222160228114863f05b40b7831f1e9a069472685db1e790c7e64c88851c5a01cc18f488581be380c94388a6863f07243fa8e4d1e7a0e241bb816d0502015c26a80c283930c7c007804d03910c7e3fa8e4d1e7a0c7c7ac846108ba37247a6888522463b72442c7f5063e3d647268f3d08ba3d3423088a71b910c7e18f8e4d1e7a1fd44428dc908be3d3472282931e123c9c3208615036a10940b88377070a05cc0b78e59007e4d9c1448833041e47948048e8100de00ac2fa81e505f60d3c09d4e458fea393479e88851b92117c7a680911dd239140ab8e589c8b05c40b68e449933053c74048858fea01ec32f8293110a11aa453c1551cb10a4e1498e5900a63c34149ce4d1e7a1fd422a8dc908a20a4a3fac7f519323c244538ed71c5a01b40398e729daf3c4476588a719323c243fa800f1c9a3cf41c4837706fe0e140648ed71d0201bc6e48f27087210dc7ac8f4d26fa4a3489c8e591ed63c54753828705fe0b74151828f2256306278ad28d26fa0e241bb8f15050a497278ac38906ee0e14123828505f646ea76bced7114e393479e8f1511f63c9c7a6843502a23d641258ee89e2b37243fa800f028e3c365788e589daf3b5c7864f11914e326478487f500e201dc739cf271b923a0421c84371eb239cc7a64b8382461ed2453cb83114e1fd276bcc991e12393479e8e5101be380a5c1ced702de1fd402c8e4d1e7a15b42b9806d00e201bc47d8e2d1d963c9c7408f4d0a42193c28390091706211406690929daf083c76b8f0d811e372276bcf0d1dae3d62786cc991e121fd4007822f1d4e18dc20c4ed799323c243fa800f1c9a3cf49be820f07120ddc142822723323a9a64cc7f5193201c46e480751dad32663fa8c99114f393479e8dc9114e053c74080731daf03947164c999d963b5c3fa8e4d1e7a0e242b6837f0ae601b403788fb1c5a0a8c7938e811e9a1484147850719313b760ac8ee89daf3c9c2148f4d110b393444247f583921fd47934e51809e128490e47f58fea3d647268f3d1dae1284784842b1c9a3cf476b84a11e12120c3fa8f591ca24b2c6e44e518c2a190401a8e51080d3b5e1c4837702da05cc05f80c3009a0a02728c05f106647949ac47f583921fd46e48e511d151fd67268f3d03924df4784816f0fea3b5c765805d04363c9c216864f236a2d24422880503da0a2c06692311c593b5e3fa86550416393479e81c926fa3c24793842d17ee089c1188ea71dd20134315834f03c91fd60e48ed71cb23b7476582410fe93b761c481c906ee3b5c72c8edd05023a9c1078e4d1e7a01747868833105e49849298f669e1b393479e937d1e1200d40b68f27085a4dbc24180c29dbb091c3fa4ed7871205c41bb816d00963b5c14081cb02253b5e0b6817301793a46953936e9d17010c0454e5187120ddc0b681730492015c14080430179222644491e09c9b39447268e0309960e241bb82810aee05b42b28173018602f402784a89ca3393470184cb0aee05c42b28173009a394426585770ada130403680ef1b9139ce94681471cb139468d384a92439393672680eb1b9139360718e2d014601b40e44e3d8b560642712c61104461992703c58f07421e026ffc12b0e323a2a6fbd13307c537ce0b6816f034537be10d82351d8d19f600e801f0ca219f2641c3111905378e5d58dc49bbf05b40b781a49bb3206443d4dd18e46147a6cbcdd11bb203840728d969bb3374402b8de31b2e376472880731bbe05b40b7814f115237ea6f1cdd102da05bc07680e908b636f26e8c05700da15b40b6816f034a15dc528c5df098127160a58e3c8cd701043118de326c5015e02b816d02de116e2ef81a4823718bc02484551389) (q (ReplayFast.packedGroup 6 0x38b62d185c49c534a2c2554e27859236aa6fec5a10b0617126fdcdfd1bf615e2710c137260d155e8e6818e861b23843ca87910aae0c3440c4e1d8b52049c0c74e178a6a1722709c5c51c1f470c3c94ddb8a5a45126e6c3d5270136f61c1837303960a026d5c2a50552025c9cc4da7875a4e3417c4da3875a0d6c0e5938d2739367e2c7817a9b37141480b4bab88f2135c257499782f626463f288df0f0123ee03a922c918b014c9d648a7815205ea451c7010c19204617b810f2431201e0e582568ffb0f7c93c474d809a09f40f346c58c5a317233ec6410c2a490c01a8895112645e48f292f7063314c4630431786320da418b46698cfe1b122bbc05d102115963f9902686ff014c20d429380de46a20e4c17102e639120d6c06b203d030e98281ec8063135435e402f80e60512016c02f006200b46de80c301ce366a061cd970392030c007867d005e00c40618db906fe37040398da300ea36ac3278059052607246de842f204a4d4c43b8dcd108a3754402865720420a2c6e440c386fe00bc0188dc11b2e0a4c0b79231051600b46de80c31b5636e421786d88187228c016c37f005e00c46e08d97052607240b684a50cfa3944061802d009601346dc8db304d6367c6d3842921b903160628f1f1e3210ec77c40c5818a3c042178efc818b10a42138f3480631ff414981c902da05cc2b284250062015c33e921d017a388424184a704d606b445180c4835b1ff40b9816d0062015c05e826b0392487425384831c421594212829302de06b4918828b0e9a114c46241ad8062015c3fe81c91c421594212921d094e05cc0b680bd04d6120c33e8293018b06b422980c48063159421287fd06fe07242b6857300e201b403785211b2e00c490e8e21094e15dc33445658aca365a2bbc17302da02f4135921d09060a4c22989908acb1ff42b2808888a7188c22945658ffa072433e88a686ff23ec2b2802f06fe201c0e48d97107a2eac6d986151b72190414985770ada36f49ba889323ca12fc26091b51c4e36aa2b2c37f0aca23ec453480791f61d740178dc506fe15dc2b687f50acb4b2c02b437f8eba0a4c2bb856d084a0dfc22c845f0ffa159479188071d8e1304451c5770ada389c25f4807914605cc0b7806b23b638a440380dc914701c40368ec723b638a22b2c565039205b40b98e17114515964518425052615dc2b687f50ac9264677c8eb723b638722b2c16d02e602fc24180bd04d615dc2b685650ae605bc4c8861508a649ac204864126ea224c0629231256e397425f49918aee15b40b78ef91d2a190430b8665112606b495b92311d6e0a7c25f48c59df21b6475b474d8aee15b42b2857324d63a3436cc06b1c61114e020899686ff1d740178d971b7237141bf8641005e365c21284511b6618540e484a5052605b433e80c3009a09ac6d3935500b50dfe0e48e4108d106b677e80e71c39031620480e71c25016e020862323c100be0e480c5005e016c0d68d97084a20f41bf41ad9d9e114c36c40318cfa365a017c0c5005e383c6cb402f9c9a016c462802f006226440d68e851bb64a34891874c9323072406288c5006600d471689911d2938b60e480c51c4305b40b98e1784fa02f2462c0c50392365c33e88c51b2e072402d86250ada1a1c70b86b30d6a120c252827d1c421af471380ef1d7e3a447164e2782e605bc14f807501b9388603d80ef1f4d385e0628d97039205b40b980bf0d6202f2701c01f2429316e0fa82a2932f101c8b891e09323129c90e445388a6316a403c28b1c610316062857702da15b40b7845b097d0dfe4c884a50bb6136a062c1c900b60dfc32a856d0aee003c02b8e03053e1304062845d100d0dfe4cb81c900b60dfc71080ef1d7d0dfe007837f01ca385a4cbc00f00b607240f48e55132e38841bf80c5801e015c02580e5018a05547134e21801e015c34386511cc61b547014997801e015c0278e551d9e07a402681c900b6189403d82931c42119c32889969cab1d7402d4e4d81de3c62718c64f23a538860f4800f06fe039471090251c6126464c8842d087e3c624c8cef908663bf21bfc38906fe0a944c84e03802a005c31286870c1a380c724c6b301721ad202dc1c91b2e016c212883d1c92016c6cb81c9084a20f44e24e45836a0134015405b80b6365c0e48f231c8a3a8c0268e4c9c8b017c7228f05006a0a4c0e4816d0c4603bc0728f391c52129425d80c31eba09ac323908123c13936077867d1e7139160e48e418c5e013c9a34e0f8cfa0722062c0e51c1d016e6cb8e4100b600b401a803301de07240b681731c5a031413e93271d29016e03d8293039205b40b9805b01de02fc33e80bd1c9a09ac13e883b1c8a3e9a726c4831bde38b202dc1c9001e3954726848300b645e46f780ef1c593956026800f00f60a4c135805b0fe621c407280ef1c2612ec7d3405b80b620fc07280ef24f6388425d8f1880b705cc0b7805f00ba016c75d8e21053e0372726c16d018539163de88709c83365c14981c902da03bc720805f0c8239147a084a50cfa030c016804d04d63aac84088709c8b190414981c902da3914716921d018600b4027804d04d63a5430b93569c8b190402f829324ce4bb2720c293039205b47958f19094a19f472880c3005a013477c826b1d324bb48cf88709c5b12942538efc9c0737241c285730f0a) (ReplayFast.packedGroup 6 0x1ca439587210e7a0bec91c81a51c0605b499f545799560acc60854558b6612faa29c06f280550160e583ad008a010ca025451822a0bdaa27c65b00ea0822a26c01101b9512e3f688e91ccd04ae2d483cd1cb204ac9ba538987424e2489f544985ce0e32a23c80f0fb5511646e87c31cc5510e03b8feea8830eb40eb811105ed50fe16387250655509e05a9426a87b01bc0a0535387424d4aa1dc813062d50e6021827ea86f036c151543580e6475aa19c1d70502392413f54318d7e4f1c47487ed27d550be12e82a322be032435f912fa25e38f26d3c1d91b4d50b6037806d03314c2e037930aa85701c410554298ee64542a13c3ad02fe02bc8b882f6a84b10943335423818e38c2a10c257049e507e038922ca83b4b6417e53a9808a0bf2897d12f278d473609993a8a3771c3435f87909ac30f846b08d8a8d970f743654d619ac20d6c7f14d61a3760f0491d8395035605b47f18d6111be1f141f18aa51552228c8e64d61839609741d68d60a8330ffc27d54178d521832a0ac53d02c55046926932a9ac309fc14080bb1ac1503605a827ea817047c8a2c5312289502639581370659501e0928314a80b452c1c182f6a80701b47f753bda74a4ef29f5c5ab23a94fa62c5848d0f011c463888717251f1ecc94753e78176166498953cba31614829e2d3cb040a01dc29253bda77e130a451c2c7267642843b988a2a76f0eec19f83e297b70d1c19f8bda911b16f41ef888ca75f0b2407a82f6a73b0e543bf4f0982da3c241c65399a40e0a8a451c2c721420f543ba8f1e8da34c1c45182fc8d971b443659150a72b1c1c0e982fc8d27099434953938e1a4ef29c7d0952246196c152538d83a20bda9c5c1d105f94e0e1ee85bd228e183490a86d1055949263869094911b22349248feaa7031e1417e537f8726229a7aec263071923ae7ae88ea9c4f0dec1c18e26a6ef399c9bad12f031d4dbe7339383031d4da67b793678abe15bc2585363837645c2722c3c11c894d669e393c51c794d5e0518996a6ab15749d751a78daa469a9a9d1350fba0eb42c787831b3e1e049a3c38327254cfe3ba826107194cee1d681d90e0e0be299aceb7041142162d590849c8b234c46f8e451eb94c9e036808aa63b31b47938b3c8e6b02ec39a530783b21c1c17e525d81ae4972982c1cb0d2a1bac6d352e987920642970c0d925d14b7e0b882c922814b762c783a1254e05e296bd1a308d54af633987070ec9485606a9214a57704449f452b1849e01c412b52a7a2ba4272948c6db0f753c261d682771e114a3603b8208906f16742bc46a3906e1a8a945c10f022200aa93cc4f7249d49b61d6838305ce09fa933c4e90af14976068802a911b083444680750ff9494e33c9198a497151429251bba37648ea924c067111a01dc0cc52418dd61dfc2c38d7aa4770ad465551bba376363291ac38306ea0be290ac0cf005546ee8dd9016893f127c23551e385961ba23ddc7bb1d39474e17c82fb00a2078a8e6c33f1a1947165528aa90c1946ee36a81a9234f0f748bf469388fe1a4a8b8c2c9005545461d6914122ae0b2c3064991873e163c4c88f26a2730adc5f447358b320622397c7350e5d44ae0fa80d5054d448e15291230551449e8ab933f0719448e03a820a975b0aec15c8baca1bb0acc5f450a98396094284fc3dd22f9424e165838ca10b03340c84f159e2a0bfa840c3fb097d0b8e1d682e2a0c337dc8ea502788da1194024932a977b0aec15a8bbc8dc71b8c306502180e208126b0c6950f02161c2c58d6085cb0eb40b6818905ca450280fc09d04d1405e15c8c6ca00f075c14142e385020b8c1c64feb8b7a0f7c3cd4fe385763042397c72f0c193e9e130926c9ed713542564f678e4a42527aec7c507c53d663ee88a69ea313549894f4d876602ec1424f49876602ec8aa4f4187ae0e3279ec12b0b52063a79cc3ad039636f417f4f2b83a6095a793c58f27bd3c8e12e912c9e3f1834786820106553c661638eb69e2b0e0c1434f118dda2322786c7210e521832784c17f05ed3c161638fe2898b16cc2624f0184ba0a0277cc427253d3bb6321908491971dac465467d885619f2774c461255d06b621881ac9c4b190c7124ee58c464da2770c43d1fd53b7621593349ca318cc7284e2988f238a26edc5a11bb53b5e31e93289d97184c6164ec780be4d62761c5a928093afe1cc938e9d7708848934eb7875a4e720e0c03d03813ace11490608edb01cc97040f382d203ca270c3f709c11a163b686848f9305a43e447b982d61ee204ac16b01290b160d982c490370fd440d480987ea20223e7c3f50f9d11de1fa84769ce70e747394e678b56399a72cc3c71cb139562d78e549b3f0e846cf4bab8b222eaa755c04126dd372632b8dc89d4f161c9db4ea388864a4274ec03f25753a6603792389d2b0874925487580d221d2718c5bb1c611d36318874c86ff18cc1bf4e9180aa4972746c24926ed3a1602a91ba9d031dbc0b683b70f0e1aac352857909c6183273ec3cd226223842d58e67031e1c3408f85229ce71634a014e6fa0c620f413f4e6b8bbe136a733c3cd0f251e0e1d0858f0fba44d40bc87832139398e2c38107074205e272ec1f3247539662d3938a9cab11e426b84c49ca3104c2cc93ea9c9b16249ef4e458b5644c4470818f06161e4a453c58d114d38c61ed80db0331))))) (q (q (q (ReplayFast.packedGroup 6 0x523472e826d14661bac17d82bf85f20144063426d858e0e946378af50f0623944d589ad07a20b1c0f9832b0e1a39741d287a50e561cf43a28c7118d20bec17c82550b4e014407a806f1d321e3c01592150d7e4fd2053d3891b2e0e947f183d104061e9440886bf271a362c6c68d0d167a4c743b4839f078e059405389910fb609b44708819061a1e4415f83051fe637b49a0481190224e340538b3ca71b080c6364811874a3f8c1e887a5040620443758c6d1b1636345548d0d154a2cf43b4931d073e0f1c0b289910fb609b489888e11032396415f8d8305f60be4028830f1736036c71893f527f10c3e1e385ab1cce0c3c0c75389874a3f8c1e8820301464e24a46938d10221baca48923f0daa0aa29c4c203074a3f8c1e8948f292248fc05e817304c64fd435f8c6d1b1636346868b3d0ed24c741cf83c702ca26443ed87c304da23841b78791057e0c1418782fb071a386c08180e52711424e3b99092a923012c02682fca91f028c10186eb102328cc408538d8706098c05e804b271928ce6c58a3316792046637881115e9523660882b718d9522e15482a3214f1964105409d813a429a95dc599075e4aeaa44d2d1259a0622a43c4e50af152161d781112719520e185815ca90316cca32547f8cf20222a3ec7eb28f71f5c0af5479a8e60be40e986b4a8131bac08193d894cf0f5ca044a6394c6299c0155125a8ee449417b536f8b560f3489888e126dd51de17b863505f551d63868528a39b0f5c8e64f41858e3d023bec5a90a621df2a39c2f90c62474aa38c7eb0fae056aa37c24f04ae01c48c3546b81f2045264cc68719321b5a42bc8570929517647487ed1c3950a60e982f8a84f01cc09d4fe39956080c7f1539980da021a9a1c5b703314ac6392832ca27b44f484e52a78fae05727f1c2af18d928ce9538f268da33eb47d1822d1f65080e101835b075a3f8c12e8203039609fc51986d126853f8e91d945d1a713c2605792b100552ef62de91468da31c143684a33a8ba06aa517d14d07c5155e2d485568fab1f540b142e58b123c22101cfe304065174368876f075a28cc5178bbd04ba377c0d581a90b360f6c96f914105ca1c1416580b50f0e485435686a727320aa28dcc58907263c26083817885d301b403882a284072ef4a2e86d10ede0eb48dc8ddf035606a48a091570b3650a417582e90312080c2dd914684071dbc2cd8f090d4e0974a2b92df242a509c3848203054546e65de945d23713c261d6946b1e1251b61c182e9050151ae1d6828305ea0622a14c59b0ede0eb43c3946d070651aca1482fca8d70eb4173946aa8db0eb41c6827905f12ef6a2e89c9977a2722a35c27d0311500e9959403010d518608393d8a8bb1eac3685457875a075ca065439875a075ca1c527da5a2011493e54338cb21b5a9bbc5ab079a0b1c195943726eb1c3408f93769ac302a40bb46d18da235841e891b8a6af02bc05052858742229a8f1c231046a086c856513f8d7e4f1a6d7c3a1227d35866b08daf23c60d6c4e451e39b5e3584368837d06f60eb44e481cb229649dc17b4dc589c61c7c38091e29b5f0f9c368477d89be155a368c6d11ac234e2394c3cd0b564dd49e346d186b21ca40db877d04ba0eb436892850396452c0fa8281034a509c05d85f50c061aca30ec61d1b8a08cc6d752858da21df439481b7034a05b4a30877d0da20694394825d286605b4942820b2246007c3669356a8670eb40ec9307285305fc13f5357a852481a942c3ad036e09742fe86d30cb650cc91592e10592043c96f82fb0ae215ac3a981010a3e04fa48dc2f50ec91b463be872928ae066c6c583ad26ae246c12e914b03960a040fb81b701b645f434386d1250a38c2a2bc77d0e5205bc0db825d28ae0aa4a2e94619552228aa2ec659041601dc718545781b61df2a21c07d28d550ce2fc85ef075a50ca394c3590e51505e2158fca8e531df4a0b87a50e52510c6c6542f879a50baa21cd0d28862e6a394c2c706561ca4a1b5443878a50baa1bc2c70651505e3be825d286d43762948c8f8abe06223becd6121ba323c1598d6121ba1df41ad8be8a80b100487450dd86b21df24cbc3a10b1e265a408d2a71b3d1df66b083ad0efa28cc51790dd1392072ca0282c703f20bdc0d58111102150163be81a91ac21df486e89c903965014a2150dd8efa43740e5824d03525016a028d61145e28cc0d594531023072c1d68810a1bb35843be89c9a1ba323a4a4d25d1fdd1df66c583ad282e515c0e5946d28ba0b1c0fc8eb705ee1bac0d2816d288205fc0c0810f22960a0c1c592190d2a1cf44e48949228e2a0419680cd0b3e161c08f818d0fce1df2a2ec1cb28de095ca3081cb28de095ca2e81a4a8df072c0db83ad00e250148c385fd034a2046a13914b07062042a36cd8b28ae4d5c0cd8b3ca887095c32a9443230d48863599220a8d736c41198dc6a8d30624a33c55d0ac21322a21c0752885519623c84c8a8c715d4264545f845a3b92a0bd4570396093ca2f941703494d5e0e583ad07424d5c75b82f70dd6040c84e915d227d4d5e2c783a1070636f48a5869526ad517ea2f94618ea23adaa2fc1cb28bb0e0c8a5817f28b71d4417e545980de04eaa0bd45703960934127819b280a072c33c866f0cea1d440448eb71b4648d400c801f003a0b2c8a59417017d1ca616383ad2676) (ReplayFast.packedGroup 6 0x15f4596546d80aa54ba7bccf7901da3ee2933c3ad28d9478e06d81a49c27168c7094fb3a3c63ecc10e82331f593ece8f18fb304323ef2164c2c9070e0b2c9335539875e4d8c17d82f9036a4a2aa9bc599095154ce0da9532aa6b16943e3818ca7cb16949f2818c9913080c05f40dd8022003c06e4be397c60aec1598c8897c72edc15a8be2966b16042c1857d166954ce0db824caa6343f488784391fa54cbe96184bea11318bc20946d1a302063a117c5a527ca063a115c047264d085e3b882c7265d085610a90890456085c11786d0a113085411b82210da108ae7d28223210508568448215042608ac3684215a15a08547de5089a11e422410f8fa8aa5f0eb402780531e2950de0398075286d54b62df81aaaa5716042bf8b8c974f16049ce4ba397462e9aa94c5810afe348a8b8d15722e20e32a93c8590b8d2ed607280e71fa52e9e5da82b3055e2e9a5dacc1b056e2ed2a92c3c90c9124ae49d892b27862552a91c5810afe15f46b255218ade1322818d03101ca3eea5d1c2b9056a0aec5d155198a7e01fc269844e8a2316842884ff9a0623eec06f8ff8aa2305bca8c8198a9bf537ca88860ca89b01b4a268088aa3f0d540f9841d1b99547631a870aaa3701dc8c3551986460e32017d513005d5436a8994269fc300841668fe0a72b0d6c9ca540d839a5032191c3232a19545e37b810b1f295456021921eaa27008400d80dc8dc7451c3718578aa23380c01280dcaa1f12ec232550d81f61b9637282d2aa1719b4235473587661cd23cbc3c70f2d42161e59084a9370f54a4d54f7a9ee4b42a84d2d1008a53daa38d471031d0b8616082e0a94f0f6ca53550780a209faa77c2cd29dd541609b8e30aa0753fc3854079826a01e2a80c3950f0153fe38f84e30a3d53f62db816d129205fca7dc4e502020e1c2bc54f982124f62687c3c5079a343aa03c2c10676501aa7bc01b023153d622f92d8a9e717bc318946ea9e314a42a454ef86aa3972a76c54509b553ae05a8188a6eb0f540f983cd0b5639749ba832aa9d30ed41c654e786aa0caaa72c1cf049d538e13f868729c318c435942e187320b84a4a54df8046007406e54dd87b216e4a6d86c90f3545a6428871a8f9b0cec18a454f820a0e640b2916905be153c3e65169873204148b48ebea9b716e4306872f0d9e1e6a8add15b1051536637384e505a5535e19b948ea9330f441d3949897d30f345f454d5859e0caaa69c1f307aa50ba8a1c55d228553460f983d522bd533e1e08c70a99b139c37454cb8e8e532a9ffc2c127fd532e3a986e8a7fb0f6c06d93fca8ff51fc12653ff866e4ffaa64c77305a20e32a63c021002602fa9acd13111c24d628b0c6f70b0e04248b054c589b61302a61c6bf0f1d530612e80db1b991e5e2d38796a97f52548ae8ea6a97b0d0c5178ebea97706d40db824ea97312ec7f742e182160b82a5bc1cd01720a0aa5ac043017d52ce2f786d6a44f04a491354b1859a0cb2406d13111c238f49e380c910194f5e12793d704a9203635f82ac8f9b20343e654af8daa0a92a56c67904a94f361ea81f306a252b43f688e91cce4f1c38686bf279952b61a883cd0b5638f40c780c9023e52ae6e6947b8706397214dd47b0fbd027614d809ca7af011c9eb54a983e610749e981931b99529e407881904b238c406d811f054607a41895227878e1c649138e58a94b07fc15154a386420a8aa50c25d22aa0a04a4fc04d293b18ac0f2509f8daa427aa4dd13111c24dbc1c19358a93309748ad88e50fd24d62a4bc58f1d7d52561cc8589021605e29e0c58f02164f02a49c7dd1052523e1dd83e2a2b70e842c787dd226a456a9acc3cd26b13cf61e28f3ca2b7367c8ad8780a91b1c349dc542384ba0c161ed8304a69b01549a651698fbe203416f42e1a2d20b823e1c8dd0f863afa9e5c0130036021a9d3c28505024db6026936c9fc708a41138fbc8407013402582f6814f080c0538fe2a71b1a24264538b876251cc3c34fffa06e3ffc06f8fd2a713031c519537785f6014417c40a78f56029a892c17f22494d06012801701794c762d583cd031d38f61e68e3c99db28cc02382f697d30f8c89993ea97b72f6c676834117d14a4e26a85b701b61af2920c5bd01b61b54a32513984c602c493850178b664f2a053c0a7202e0d6c1018bad189b44e4626501786b2029a7f9c1332775029e05382031fc7405c69c4f5d8c5a1ad26cbc11103ba0bf2638c8eb0f2931be28f814098d3098c9cd430f837206dc15240a79fc6029c1d783d102da0c3c163819b04061e9463482fb05f2044408781b5058e3f8c1018aa91b1a2e6c9bb81ff03e64b440158c112332510c7ae4c69858e1cf419581f329190c3e1878d8a95eb4e9c1894a3385ee51dc0f1430f814e0c3c5194aa58c621ad2519cfe307a21e940cd8203291a2aa46868aa51b1a2e6c9f587ed11d239649e38d830d7e3714519430f814e4e341cf8fe307a21e940cd924111a634346c6830f173528ce519838305920aa49708111271528ce1d7816d290a26ac17d82f9021e074c970860d03ee0a9a3cbc7190f2d26b616387070e023c7a4d5c7752525204636686d30c190c3e470913f0ed60f140b3913111c238f418780c910320964154479185f20144a11430d826604b4015430581b638c4136d48b00ee0a8a053c1ab1fc6080c1d280a7058e)) (q (ReplayFast.packedGroup 6 0x4b6e7b795b0a44710ac7b78db49ee318443314e379e9610e46e14b6186120c4473848779d6a39c476d88771de9227644e8dc31e4210b4781489d913a36d421b8efa913b10a42218dba8ff7083c11d82450ff62d8471b889d1ee13a1e9118f03087a3cda44ec747070e0e04194838b0ee615ac3b885712b6a14848d0873b0cae0a94944889d1d7a39dc79683070522321244ec43508623b147688e870c222272944cee3086a3b6a743c06b10e649847434f719c6e2d843fd84250ad615c429492891ede47742128f70a51310947b791a0a44711042238efe9c6f38dc3fd51dda3ba10c421e8efaa3bb3c6c2158efea343468421584351e05468679084411df540b67b78efa96c31fec5b08e37884a011c8ef4b61849208ec76482451dce39fc18383810716083c02387fb084a3c941c3832910e64c441518e2b051e15ac0cc8b611006210c327806b25b51fee12487fb1e4a1fec124928904764adc76447fba51247944178245041e1fec71b902d236a39da816c643244646d476d4e3784761fec94491e51cda56d475e806924211fee11d95b5041e4a2441787fb205a3a540f692c9051638dc8f2820f105e4984964830303da0a2c74a85750ee615ac2b187710ae2477439d8657112246828eec503084222447114e378606091471b88911c3538de1079289105e485c4488e36a05b1fec11d928923ca484475e47fbab7e0004107823b2512178444a9179105e571c03595c30ff657241488f2d0cae56f477d84bb1bde570424191dd205a3ca46fa827d24a1572610781eb060622423fdc38b0ee60e043b8828b054a07ac32b83032b7a1cec77d851b1e4220c492f8e4b0ff63cbaae3c23b2b7e083c12492890bc222548bc91e507160e04ae382a500de011c04486572b7a3ae475e80651c3200043ba87730ee206d425d950f2b82146c8ee873b0eda3b3401486311e19571e75e80651c32571c44755bf8476091494491e5105e56fcae18ebd00ca3862ae1ce9500d6388aadfd5c3041e56fc14595c900d607ac1848f32ab930e1c1c0832b1d7a064c09f95c78a06479aadfc387070256faae2c5450a3d570e76d806b1d695706760806b1e3556fe1958890a513224c122823b0492083c2f08ee71d923c9494482490476083c44985e11d923c9436c82491eca08ec76487750ee20a2c1488f5f0cae1b5aadec7750ee606d41fc86370c1956ee30c84ef09121012adcc8b923fe3db2adbc7531e4156d632086431d7956ce794811b1e353b467a7811b1e6d38ce7688e231c321ae47194ed1a3ca20bc74a8ed123963af2ad8cf251e0e10b46e355af8c2a184c78955ad80e208fc04540c3843a01ac061406380c6087414780c2ab5701c4023823b011556a6328865904a1569e277861f0dfd5696282864b0e39568e173901cab43190c333442380d2143c211559f8ca219eaacec2db0f75030e32180c2a9470e0ca51429b820e0a6c17246cb8ee21b2aacdc1071b5e45d4acc4e8b88be3a2a9b6c2ef26d900be0c9802ea5cf11ec257520f8c9e483a450c48f00762284973520da41a071aaccc52d1bf94b8e03892e291d723ac9dc55278b46549c9dc4d4389a613446a14e0f8b46383aacbc1772b2b45d42e15593824a0f1411755918b2a062278ac3ad03963c5294acdaf252a063a913c2c1244d389e16588111c4d556e382956ca3874f1c8e185c8a99b19b423254a98a86069246ccea70dee2362890c3cb1c25081e10382050bde4482604c57d0b023022a1fc35129514fee1a7943e9ac316346b0517f87b645fa740c3932ab531a61cc93fa8d27034c63442d185a253321c4c6cd0d250dde1c4802d0d2a0ddc142441f80d6107a6d5c59b1d010c3e1878daaab1f16cc26053e38b564f8a3a5c66f0e9556361d7928b26c60bfaac5c4cd0b9155e61c99578a99305c4a644da78c4e369aac4c72b0a3d4e8e2d193a30b894cbe2d9932eab0f14fc29d8bf0ab0b5534a988fc5087a3f62ac1d25905ed56061cf877eaaff16042c18924aafb168c2d28b52aab70e74aad557b8a6614e453d5579945e05eaabbc56b098154960669524a2bb45749e15575877e3872ab9c077247155c63ee8d9f01460eb414283830f0547ae1df91eaa5d303349744f7b81ca03840738f7aaa4316cc2904f7781de03b47bb45678ace5482368c6d10b8d55be1e688ca9fcf55bc7c380e91fcd40de84c851e976b2ed481b80ef1f0d43467da842b1f6d432e865842d21a151b6a368414a06f2ed481b554faa9a3f14aa78fd8aadf03840728f7caadb0ec43c35527aa4e23a2707ce0f0b8d4e8e9d1887aaad70ad4ab4c2b91849559e1bd837105f14e969d2820907ae04cc7f752c3a5861322ab2c211044e3ebaaa9c1b52aa5558e2cd8786aac30d6c5d1555f8782232a9dfc075277d55762b58575097d448e1c182c72245556e1d08c50aab301fc0b04f4182de3d02aabc13b0a4125b63a982fa92c325b415a8960aaab0e4c0bd554daa9a43d42169106aaa706e41405551aa9a3f14aa7c42b1f99553621c844521c1552e2bf857d1a3955262bf857d193d2a362c0857d1519551e02f8edcaa8b524491755439fa641e40a690d4aa831a5401653bfa77e4d14909553fa0c6104c8c4863305f906060c09147251554f630a86b8aa7714ec59b4d278a7614d46934d778a7614d46bb552f8a763602596c5830afe) (q (ReplayFast.packedGroup 6 0x3c94225844d088a3c6c79090291df50c569438e4a83ab00bc00681d501d237d411e8f2504723b6c18a87fb041e1dcc3b7845108e6201c2f0889522f20b0c0a68e770e164a1c79784f71c9511ce01781d5001a03a46fa804d01ca388c11c8edb247e05fcae64451805e075400680e91bea01340728e23062a08f47928615006a083c0e7922f0906231c2f04315862a00bc77d4315862a0754017800d04723b6c78d90292b9d107e7738ed91de249e472143c39ec23c1c7b28e570db6567218ac0ef03ab00bc3fd8dba81e720e4788869e805f003411e87fb041e03cc6e38641062a00bc6e185e1112647940ea8db52b7a196c6eb836f8a0a479a0eac00d0ff603cc0178dc3062a08f41ff846b03aa18d46e9828d89de35220eac7fb01e6003411e8dc7041e00bc1ff846b0c2a0c542f0889522f20fcc3ba87730ee206d40ea8dcb14aa356c52792070c1a373c0fd865b0cfe33e43888dd683ab1dd43b78aa50d6609f42418d99007637ba017c315001a08f43fd80f31b8e1904107802f1086226c8ff87531ba500be0da87730eea07543fd800d01e608f46e3831506de36d41468da50c2a0f0c017860d005249ec032876d1b3900be0fb81fb0cb2373c8e5802f1b390f0e107850323dd0e8e28d805c851b0c54006823d0ff603cc6e3806924f50756006823d0ff603cc6e3836f1b6a0c5432082391b62083c2f786310c6a07540e98dd32b7222548bc8e9d1b420e8c14640038d2e000c46443a380d248cc6d2436f801a1dd42ba87730ad60fe431b9207205212fa18ac00d047a1fec0798dc7084a488a0b5c7471ec903ce079800d047a08e477380ef01d203940ac8153029a3cec7008e2b1e96395c73f8193115103ce10784392ba6178202ec7730ee2196c193873a801b1fec107816b24b600346d6805d1d723af433e8ec501e61d3c76a40f38cfa3b143ad8ed3088a3b2c44a889322f2479474e88751c7e39b4028903a80bb1fec0068dad00ba03bc760405d801a1fec6d6805d1d8a03a40728de91c32128492b95d080bb18dc0778ec108a2131c0748de8801b496c0b587fb001a0d6c6dd83151b6a01748fd84351b7e03cc6e1405d801a1fec92d805d112636ec03595be862b00343fd816b24b60174449882f1d2a36741078dbb00d649846e7828d0cae375c92a8da500e6479444a91790c2a10ac941841f1b8603d43ad8da1012a374a146c7fb041e56f476e8db481db03b46cc41238ec2370a04ac42b1d39017692d820f0bc200343fd805d1b6a05ac92d8643041e109433186110c26372c6e988b50eb636fc2238dc280bb496c321820f0c2a198a006d25b001a025421c805d0a4d0256006882f1126496c321816b041e1dcc3b781230c6e49dc04a866282470a34a8e95af02450a36146951d2b5e4292161c615088a4a72146c28d253e0252146c643051a509445a428d9ede10947128f288247568422584451dfd003692d816b001a112c226844508723c841ad8f1b1df603ce742805507160de457740958c263cba006c16b2a3a083c02e925b234a3a5432192c9060615dc14595c9012a003471a8f2f11224c647444095a34a224c95b8efa801b0174107816b24b64694ae4889b01d222548bc8839113256bc2bb828d1d2a190c96483c3035e0cd43b383f1006a37bc94e8e9d09ea13ac92f800d01de0ad4157809511920b0c36d86ed0de21a8407984750f6a048c3e484b281e71ee424a836f10b60e8c3f28176812b083c0b5925b234a572401a80ef112a45e492f805d2b5e4a7427584f51d3a37bc1f880e9243615dc14692611d2a190c96481af066a179c23986850f721a5434b88150dfa0b0418a925502be1f4c04a80f30f690c560de925b0aee083c0b5828d066a190c02e92c907860b042a782af056a0e2c2ba83790702158c3b781b5280e0c5408f812906ba31445208b811a6a2c840e694fd05091ee63ec87b91706057a342c47310ae1a12ae4d5af041e5682a8ec7730ede4b6e177951ca53f18dc3b9876f24ef0bbc38551a5a4b6083c2f0925b00ba469494f80ef1e354696ade8055234922a60bf88a8a4b705ac12392db24ee39fa577d25b15de0a1293bc35d048e1fec6e380ef01d23cec700814f028e3d2c72b85db24ed4b6e0b58355048e1fec6e3838b0702039496d8e2b2b920a92aeac7611e954b6e07292daab97039471555c981de12ec79d52db912238aa0b5c7fb02d609527b9c1551cad3bbe21292da949705647a5416b8cde05aa503c5df1e6d05ae0da862b02d63bbc3fd87750ee656f43068a4b02d21d1475e8381070e0cac7998309140e056479080ef08ba3c6a525c56b07021dc41c385712b9210b43a2832b1ee619e452c8a070e32292c3ae851e9ee73b54107838b070219e4ae582a51ee60a444e155c9ab921d1478b55c99d72083c9518803108646f43ae8f0282d7572477787fb1b8e19bcade8db502d636463a28dd682d736ec6d6820f061248041ff81698eba2272006c16902d636440d7800caba710e402f929eaba3055471f55cf82b23c82ae6c1531c953bbe7778ed92b7a57243378ee69ddf1fec12a87fb1b623b6c2168eb5041e57343288eeeab9b3ad410795cd1ddf409477755cd841e572e3ba87710dae0a2c36c55c98ff6197c12a53198c860174449882f23ca4c648df55c7891e101aae1c439088a3beaadfd1e524f5) (ReplayFast.packedGroup 6 0x7560f78293000e011c00681d507874cac73a41d583aa0164036806f1c223bb47364293800e56bc32081692012210c44d866083df01c40eac047001a021a0b5c2331db1001e0b4800d000e1bc40ea816b07863c0c77182331dc63d5c309864123fe22544499179105e479404a875b1ca6370c0f78ec521324d9473d41ef80d64c8c0f7920f1cf60c0c281829287871a0c22f816b0de2001c3a38f170786551c6eb468382d61bc40038169001a2fdc3a383c39dea08dc1108dd70e363b520b5c007045605ac7a54223801a4aca0eac007045607547a58f610e823d920eac2230c2a0752111c6f1000e003437d8893105e479438887531de23c4c341875b1ba60f0c744887304463b4a3adc6411d8d1bee00386fb0e233d5c39e8f548df7190437881690e22199c37880070df61d0477a46fb801a08dc11086fb0e361d046eb471b801a088a388c1691de2199c341c2370442374c3418ed28de31d8437846fba56636b2378c0070e923d5a350cbf917e21bdc5e4469f808e101617694f68587374c6d088411d39000e30a86db0cc222548bc921b05864bdc20286fb0006372a342d27508d51a0e22f95aa800f001c334c76f0ee20fb42ef87b0800f001c1158169001a11d4a218bf6843f0cac10f8bd488bb3ae476c806b1161001e003864b0e1a08ac0b4800d0eea1dcc2b587710ae211743348f030a3e3d4c23586150d063b8c11986610eca261c60a8c0b112618d438c882f240e46fc7624683808e3c0c30a864b02d202447aa8661112a224c8bc91e5012a21d4729903b1cf519a6006822b000e1dbc3b885d908be1ec43b085450aef1dbc3b89443182a304c6088c0b180e161cacd93a315ca0f340cd8b5088bb3d2c7af845f0ec2371c22e900f2b951176764870d07020e1c773832b043e101e1848bdc8787011c22f833083bb01449b9400783ba1c3435f822b000e197432581690ad615c41e18f030a3e18542038661112a224c8bc91e510ea39ec03b831d2352394c74e87551ea9101e0ee83c31e06185400385ef0c9605a400687750aea15ac2b1876f0ae23b8c203831f0d6637ec241803b0466459a203c3c302d207747a78ed711263b8c78186150ad61c342b8851f0996003411985df080d0f0e0ee870d0d7e08ac003865d0ede1dc42ec87530f621d84ad783c2880f192c1f987670ede1dc460a8c131822260c605878b0b021704285870f10f61ecc33f86831b2a207a1e1c169001a1dbc11194432486224c8f288752396304c6088bf70b024f942a28b511816301c0cd959b15c9088e023845f2555077638686bf0456001c32e85ef02d200347a587530ec23b9c1e1805103c60794111878b03ba3d2c3a98f610ec21dbc2ec84cb001a0e2c1bc8f5b050a05fc203944300e23a2a203cc1318222b943bc85c12ae221f2111c22b02d21c343a987611dce0f0c7838f610c3e192c1f9800d080e3d6c33f8222880f014400681dd863e38040708e2b00ea11740748dc6800f101c003800d036a1dcc3ba860d002e380c115876103ba117622f808c83bb510c4c34007845618d4318860f0c9605a400680071eb63c2c7b68661112a224c8bc91e5012a21d48e58e5b1d0638bc07a80730eda422c2818c611b95001e11584070e1a132c0b4800d0ad61dbc3b88571000e14a42ec87610a8a356c6ac8bf71a92354c3c585870b8221f489a8ea7199607741989442800f19fc31a85f50c1e101c325870d0456132c1f98169001a1d9c3b781b5000e364c7b086db04461e2c3c685d90ec23b9c1e1805108ba20fc46481b103662ac455187790ef637642e0445d8e1a0e041c38875239639fc715807301ea48e40a0921504120caa111c6db0ee22ae460a88c911821c6c3b083411dcd001e33f864b07e61dc4330889323ca22ac43a91cb000e1ecc36d8e891c6a01cc22e870f1ab619a460a845f0516374c10482231da511766a78c6108be374a003c64b0cc2224c8f2800724f5101e325870d04560fcc0b4800d0ad615c47a58f030a3e185420386310c6a3d3c7aa867f0db6198444a8893119247940d788751d8a1d948868e7a880f18540b4800d0eea15d43b9856b0ac61dbc3b88571036a183422e8f4f063e1acc6fd848300762104203445d8cfe23b455f8a990e1e4a3a115c57708ba08ac342862b001a1dd43b981b50cda18342b585710e1a147c54c85050a1e39ec4c3821b04623b148438ee28d0b15dc22e822b0c5600343ba8773036a19b43068e03002e52743a28f570d0a082c1a781591de91a1676a821b130d179e10f92a28aef08ac00681690a9f01f45fb44a185222eda115c00d09421184115856b001a18acacf9462894312846c88dd31b6a18ac0b487750ee615ac2b881b50e1a1d746e1851f09de14146a28a7b098f19b430644a1801a43ec3ab8da11b861d640ab8db082d3131c25084251ede05a2293c00d0aea158c255831f095113d627a8dbb1e36112479044f589ea36fc2178dc289eb10cc21b8f36898f131c2508eee89d7570c6dd842b1b69131e2508425098e488c6dd44c7884a111421c902c896747ec6df84391e3512862128475801a023a239c56b28c5114622884731e42109c79b4473887610a478d44519df63bfc2178f0283bf00341c5837903be0794318828483e343ec7b941d59e061d4cad7402f900a07c2006c1d5005e003411e87fb1b76)))) (q (q (ReplayFast.packedGroup 6 0x403c1e18235001236b21e1c21d000d0c0616a9290835f06bc161c0032ab906be161800d035e3c1c31587730eea19448078eb91c06001c10d908b1b690b0e001822b8aea55da0d7c00702d219040d78e1f0586210c44d8169046608d476c8db5012256bc33041af8c82001c0b4800d046608d410e8ed91b6a3ae4023806d01224a64ad78f170cc2224c8f2887507850026036908a800f000c2938169001a001c0d78e4721f6002478386412b5e08ac6f886651126479416192571c3d0b0e032927a8457028c004800d000e06bc72390fb00a2000c0b481df05da3c1cad78bf71e0e119423487471e2e117403892d0835f000c00385270eea1dbc0d794e11e1506be0b4800d17ee001c0048f070c2219040b480030cca224c41781030ee61dc42328469045617bc31a81af1e2e0b0c75c91bf0a8a428a161c103104a0e8c20f81491ce906be00380091e0e18443208169000619944498527001a15d42b5876f0ee206bcaae8eb9201e1302115c009000611a40238465000e3c1c308864102d2199444991e50a4e00341bc876f0ee20e1c0f2822b1e2e21d473a955d035e3ae432c910d12d906be8f2882f07e606bc8df920f0e261c643d98c170d2e300a115c00300121d1c2324009800605a400681b50c5600243ba877312e618340eac6512ab90026315800d0eea1dcc0da8987098d001e001852702d200343ba8773036a00240ea862b000e122423a8bee800f07540038003001a08ac3ab87591e6e055c76f422b9e8a13dc60341d58012000c293800d03aa08ac79d41d58012000c293800d03aa08ae2448bfe83ab1904003800302d200345fb924f08ca13dc0ea40098006149c3ba876f0012538479f41d58ea63d12004c0070006149c0b4800d0eea1dcc0da822b03aa18d416184f117e225e400442c38eea1dbc3598f4e83ab001c11580030a4e05a4006846303aa13dc5f8846708ca07bc161422b800e000c29387530602118c0f78f5b058608aa231c103001a0de42b180a3091606245fe810715bd0c063208ee1000e1d4c320816924f207560068f6d063e382a003c007000607541808dbf08c603a46fc447592ea131a231c00d21f6000c7a2861f0a4e05a418f8f3f08c611d43ae846688eb2fc4277875d1e6d118e1f9876f1e7611a43208bf112de2fe45f786650dda101634b87e2860307540038051001a10140018527001a43ec7a283011e6e0dbe2778c06860307bc00690fb00a205a41b783011e750dbe76f8f3f1e8a187c32095b9112a45e418c8df9010e006495643198076571a0f7c7750ede53820eac00d000e43ec00185270eea1dbc0ea8489091607bc315822b0d660b0e3158169001a1dd43b981b51eda0b0c30686550ca23b348128f68858725cc4bc846309de3d3a115c00d03e20c7c0778dca83e303bc6cc41ef891612240f781f108ea08ac7008d9900be3be46f5422b801a0c7c7758dcb029a4a1c74141f1801a0144001846903e24f2c08a41f189160034028808700b205fc76e8e0083df003487d800302d21dbc0ee82ed0c623db4350869f08d1075600380030a4e00344ba816917de01443ba8773036a05ac234862b098d05ae2ba856b0fea021a003c0030a4e05a40068e4f02d62fbc0038bfd0ec2394c23384ef012239820b5c00d0912122c72d831f1bb9001e00185271c9e05ac0038e530ea6000c727800d06f20e1c17d81e5008e01346d080eb1bb905ae00683790ede0e1c318863528ee396c730848917fa300437b8bca800f390c0018169001a0de43b78387036a14ac00386350c5651dc73084650d41001e29587750ee615ac2b880070a3e3994282897d17e60026a66860c800f002428380071c72193c84c8e3e801314ac3ba87730ad615c40048521213238fc0b5920f1cae210c44d8eba82d71dd43b986530c1a25e439f84ef1cc100264be8bf30c1a194c23240078ee61dc428185071c72426471f806b24224804421830311361cec75d86531cad000e0b4800d000e000c0b58641001243ec0ea91d90512224c8f290091c7207bc7329099236a38fa0f7c64106dd07560048007001a43ec72381d5029639d20eac009000e003487d8e4724ea05546da400982d619040018007045605a4ad780090cce224c8f290091cea07540f783191b6907562958169001a1a145f8400982d6000c003867d0c8205a400484ef1ba607bc8ec8e8911264794804400982d6000c0b4864100123b720b5c003000e14ac1158169001a15ac2b88f0702d63d842778bf108d607bc2908e7f0a0e30120b5c22b1e0e000c003852b02d200343b9876f0c6a43ec72b870b09e20bbc5f8846b008e1a0a001c007045600340b580031b8e07c411580031e0e05ac6e380071ec23a8c41991e5237a3d940ac87491dcd000e0b58003046a36d2001c22b02d61dcc3b7944325b608ac0b58641288618540b4800d000618c40ee82350585000e003822b02d61904a2183f302d2000c11a8dd2800713bc11a87490006375a0b5c0070456003402381d521f60244341816b0de208cc721416b801a08ac003804703aa02440b586828de300340b4822b000e011c0ea80910d061904418883323ca1bc439e836f1de91bc60ab80068d073b9c99581511cfd0756003822b03aa1a0c37881ef1cfd1bc60a88ee68d070a4c72b81ef029639fa149c00d0d3d07be023800d2655) (q (ReplayFast.packedGroup 6 0x17862c7928501521f843ee885510fa124c2aa85c68a4f02a49c3450b8fba163c0ba8ebf0356279c1ac9570890f11d42798a550742163c1fc83fd21be121c29390e908ca1d14879850509db491c54a448788ea0fe486f8efd1dfe13cc52a858f02ea05943bb87690bc2171c43d887d226223843ee91351b5e367c84e8e0701461a54256859d228e16e42d984ed0b76142c40f848701261a04404893b14ea20fc71e91cb278d142e26f850b1282399c54944ed94c229ec24384ed103d17861fe859f0b4a16842d185e1128a256c2a28dd08bc30fec26081930bc2151455085e38f4a06aa2f0d401153115de4538a5c89e7177c1fc8eff1dfa102a23aca550742163c23a84f306de149e29585450a8e2a5454084df05ca041c1e1c7df10c613ea1b7c4750a56163c1e1831906dd0f0e23a852b0b1e0f0c1b7c87d0a8a0dba1e1c4cb07f21f7489a83c289e72a1c52a84750a56163ca5f831510fa13cc2a2841f06df0dbc2e244f38a8e11d2263c3c107c5122e20f94bf150111d6265846387f211942338461803e005c33c808688af180c2fe85f50c0e471220fc0a713e5102e2e885d7228d0f0e6cf8e0701461a542568e6314b90dbe2d08a9886330e843ee913527d2367a18ac7dd226a36bc27b909c86031bac08192dc85df1dc42d8914685db3d6443e42c389de13c496e429387f2112421b90de851b13dc20542378d0e1a2c15442238bde17e435b41ef8c42010490695a683bb04240828ae083ab2f340838ad682d341640a990c881c3122c3354095844a435a006c68729661aca003c04125ed000e2b8856b001a05a400195bd01c207540f78f3703ba3b7c04a8f3b0466088c32d8f1b1e8e147c00342239d8208cc78d95c1258222dc7a386571e8507760ea80e103de3cdc0068003269a18dc74882ef03ba3d14727889f09e61cd419a83790ede0d641a78c071afa2ccc6958d0505620e84a47915b194502560f780950005087e393851e83df000c02a86372345077e8048e7083ab000c81481df01c2075479d41df8006115c7b741d581c21d4c7a286130cbe1d8407080032b7a18ec31b81691e3647c46df944300be49a20b5c3a1229e381a030cf290a0a0182070c16b01c103b610e82331d690386077800d01c2372c18f80ec81c3132c00195bd0c7605a42ba856b01de03840b58dc70c2236ec25f86591b5a08749b0416b8996000c006805502d5038600184cb012b0754ade40078a0a302a001c00301de001a001c003001a36ec0238087000e132c048c5750ad61fd201dd5bb22f22254994400780060254003803b1e4a00343158dbb08c2567c0708f2c8077001c0018f250ebe000c01d866d00063b6c315800d0eea1dcc0da860d0462261a01dcedb0c5605a400687750ee606d401d860d046225ca01dcedb07020e1c32986551e66087c75e400780063bec04a803b000605a400680071b763b6c1118f210466178444a91791062392c87d836f1e5d001e0038611000605a46dd809122f22254330863f2b6a2094799403b8076197c04a800302d201ec0ef951d0ec23cbc790846b0519077e001807b0cbe05a40068edb046e077c2358bf683bf197c0b4800d17ee14ac3b787710bb215142bb87b081c3011c35f800d0aea15ac99384c88077025400386bf0c22000c0b48efb114237d401d92ed112a224c8bc80e11b76077c0b4800d26da3cbc74e8e4b05da4c7a0efc1691db6053473b81df1e5e3a7418a41df801a43ec72588312b6d03860018efb000e18440b4800d01c23a2c79081df106243ec72541df9df63cbc74e92d11c95038603680711c6502460018efb02d202447978e9d0526392a01dc003000e05a43088efb114237d4006821d046a3af48158dba800f000c0b4800d1df63ca431881df1e4a0b0c6dd804703ca0b5401d82331db602441768f2f000e392a01dc00d063e37d401d81df1e4a0384796816925da22548bc8def090607ba070c00d063e37d401d81df1e4a18540b481ef090637bc8bc889501c2388c8078ebd043a5682161c00d063e03a46fa41df801a0c7c6fa81df01d236ea0efc169001a011c2308ee91d7a2fdc10c875f1db506be92f916523b102560018f1a80131d247a340078c2a3a743dd91790bc64ce2001c169001a000c00381af00120b0c79d86410c2a0f0c7a281df083e0c046fc924506320bb4727884101290c661198ede8603000c00381af00120b0c79d83c31e8a077c79f864102d21854420831883bf05a4006831f0c6208d4119821d1b7e3b7c7608047104a07740ef8f470602393a20fc26b035e000c00482c31e7618540b48f3f083e3d0c33f84631bf2123c351831888c7002400182c31e76001c006804d046a08746df8ec108bb01c4043441f8012000c00381af05863cec30a864102d2003411a8233043a36fc76f8ec1104a19647a3910d1cf219849328874878708d41198dbf01223b7a161c0032aba0024001862b000e00343ba8773036a194430680170eea1dcc3288e030aea15ac260900f1d82086c0438dbe801306bc00380030a4e00343ba85750ee615ac3b881b50586002431586511c06183400b919907861b5c260900f01b6107c766821b010e372a20fc3810ee2122453a942f12750f0e3ba876f0d6500261618007001a0f0c0738e2b201e3b2410d80091b8d0f0e16180030aea15ac2608007001a) (ReplayFast.packedGroup 6 0x565a062c4610189199612481e48a5f00dc494446189b20fe423384610a5d193600f8017243a015a2f3ca75278626f2297c3f9018a0bbe26c84648587000c7548f5b1ed23acc70240c5822a031451281a1121e1eb416140c58bbe04541fd85af018a130435f80c90a5e05b42ca819d05de24e452c83bf225d14be08a83fb0b5e13041f081a3032638c415a89c285870b0c52b450d94ae00dc487450b929e03344e8445794da1a744da434985824f02181c5ad0a410a361e891f8822b005c212801f011204520b4c01f002e023208ac4250bfa17d41fc845709ee19ec1fc845709ee199428687510e8a05a43c4828d047a0a4c08a8684851b142c22b83f90606442c88490b70db6179c184864d05190c0e21690f921ee42cc32586db0bce0c24146d16910010456378850d246a1bc41fc84571d9e00a400f8017022a0ebc10b8141029a14ba0b4c3f908ae13dc3a287510cca1434107850b051a00a400f801702d200d4216910b2212187c36d86fb216e08f484d935b05b21a8c3fb8777102e22ec3d892ef07c2416c1a48115029a0c0c376852e8df7442436d85e70612054c3ff880120b6486c40b86f105aa1bf41a4877707c21ec2378c029002e04620b4c3f908ae13dc3a287510a1a142c767889d0052007c00b90e121f243dc0b4909726a242cc43c81530a06143c82c9073028204f41eb91b1023105a628583f908ae13dc3a290f90ea243dc36d850d051a00a400f801700664d6c16c86a30fee1ddc40b87b107c20d240a68169060641cc08a86ed833604ea368d2fd09f51a8e019935b0c420b643fb869f91761bf2342c4570a1a054c28583f902d210b482d466587f2115c3af84f68b9f049409489448a5f142c22b83f920ee10b4839450d8a16115c1fc90cf085a4322285c3f908ae13dc14687450baa14ba27bd54d086e113422190e289db10a421a8fc688af0fe422b84ed2aa21d447ec44ed88ae13b421484410ea23f3a22bc28d0a16140c2978a871fba13b427b83f92aa23f642858fcd0b9e132c14687451fbe143c2868457239e4a9c43f450b9532142c1fc95511fb20ff42d986648a1713b4214850b1fa119963a2851e8a1713b4277828d0a1514beabd8a950a5e2a022eac3fd248d142e29f8a8089db0fe47e28fc1086a3f1c14687451f92141429f83fd09d90a4e2dc8664851b0fe444e850b051a175421484371b660a4a341c4411f9d1756285828d07f222742ea8db905251756285828d07f2227476782928a170fe444e850b0b9e0a4e1fd83fd0525173e1fc85cf1f8a3f342138fd28b9f0fe42e78433087e43822e7c3f921d210b487e450b87f23b3c6e0441f8b4a0f14368440b87fa562218cc59127e50c5633f86a2818b16bc8404037862a00dc2ee83f90632102c2ef80c486330fe42ef8450852717540f7c5cf0af100de18a83f9083e0c6401b852b051a0a4c0f7843b088e438c12582490486431447190af0ea21d1487290e705b20c244fb8a172ace0b1ca7341ef851a0fe410790df088243fc1258249219a10241fc90df088243fc3a887452206441416c86db03dd0a4e18a828d07f2083c2178429086a43ac1258243218e42c403587510e8a43c487986db242e0c2440088512b490a3614983f90d3d00de18a86ed006e10fc213843d051a1a0c342428d8dda0c5401b8427087e109400f801701123f3201bc6ed083e0c6401b828d062a43f421686831fa50a3620f8315084a007c1fc828d2596142c31bc445282d0a3620f83150052007c00b83f9004a2a042008a63095a1a54a228e06806f083c1fc85c910fa1f7489a86371b5e367c84e8e07006e028c30f8695095a0a3441d87bd038a1024a4b89e103963c9c4d046ed883e0c5421283f90dda43a486f85d71f8610e43ae90ea8ddb0c5421283f90dda1bc4871844b0bae3f02378c3f90dda1d7487046ed862a10c4219842507f21bb42eb8fc68ddb0c543ae843307f23f14341c4250bad0c6618a8425003e005c046841f062a0fe418c86830d3f1a5c7e0842f1f851a5e21d84291f951a0e1fc86831fa63f0c7e5842b0a151a0e3418427087a3f34342c75d1f9d1a0e1fc8fc51f8210c43ae8fc68633107c18a83f90d060c6443e82930b9210fc219844b21c21d74871429388860a4a18cc31507f21f7489a83191b3e381c0518695095a02044ba4683862a02044c04319862a0fe418c86370526437c21c90e90a171d749ed441f883e142c5404681858e0eb49d945e18b4e5232299d15d1ce5142e265841f0a6621f43ee8f27134a44d470386950a1514ce18a858f0b92171c29585330b3e168c2f045d7803e005c044448b90fa1722243c1b103661f2a20fc4cb062a107c29c85c908eb21f43ee8e62862b0c54161848a883f52fc20f42c38bba175c2438475150e0b0c50386810bbe3cd2340c5d1228d19ae163834b0f0519961fe8dd08ca70b043e64315890e11d42c783150b92171c161859f0b42168c29585e187fa29ec6e88a92862b178418a8a5507f221f43ee91351b3e381c05186951ed5178624385e110fa18de3ee91351b3e123c70345e188ea163c2e485c70a56168c2d0859f07fa2a6428f8723157d13ce1fe89451ba2256a18ac4750b1e0c542e3859f0c6d0c56243887d062a2972243c47514aa13cc24384d508ae1784536463787fa17242e3852b0b42168c5308dd114e9))) (q (ReplayFast.packedGroup 6 0x1d1c3a9876100d2017c85d911921fe435c327806b236a0c24017884480bf0a2c1fc827500be437c88290cd216a185418482212b4247f40f540698bfa180c36b83d105da2aa43e585f50d66061c43280c70a561afc014801f002e0fec303829f05321304115856d0b3e170445483a705020e349a781cb2a3e0b4a02fc14507f2430485590b1217e185436d959d209a08cc76e91ef00be01a42818faf1d3241a20a2c28b043a1b62046caa9099a14bc0c387d9084a0bb4063801f002e0fe43a387530ec2051487890eb21e61b6c309808d07f2437c32086030bea1acc87683ef03d905160c387d9084a180c2fa82ed0d660fbc0a2910521fe440488186150c7e1b6c0b481ed841e23b45368ab7080a198a0a2c1870fb2109400f80170856446486b91170db6023430181870bfa1b5c432828b0052007c1fd820f03da42ec14f81f32b1e2a640a2850f20f507b63258029003e01ac0f683091002200c42888430e3a108c281813d20f514be3ae80c6899b133453642ed8c0617f417685af0dae061c432850d8f5606a2176c5fd0c061b5c0c3876f0c9a451c2c9874110ca06920c3c0c70bb612dc0638809030e10942eb84db05da1eec55484cb0a561afc1fd85c910f6238429785a327c61e541dc83c70f7252e42a48137100a2872176c0c707f2165c8a3875d1cbe27146f1418790122aa425b84cb018e14ac0c384db0f7614342e4859710f6451c0b787b4830f202430185fd096e1b5c06386bf09aa061c26a8aa9099614ac30185f50b9215dc35982ed02da066c1d49147115206148aa42ed85da24822bbc52b1552172443e87dd10f623843a085e70b461e541b088570aee245a42bc52b1552172443e87dd05ca24822f3ca7512522a4c2eac1071ac1061e4048aa9096e132c2fe86030dae031c29586bf0b9221ec43e88e1226a061c3a081aa830f2aa42ea84cb0c0617d435981ab116205b48a38185030e45542f384570b461e541b087809013031c35f876f0f620fe43ae8809107310942eb84ea90132aa43ae83ed1012226426d48098ede000c265845f09aa510c12b880905da23d2404c76f0c0617d435988aa89d713acad847b587f629649f189388bab20e43b787ca818f031406388b70355118e1ce827302f5031e45b8463022a031c2ea84d5121d17560638463022a00dc2ea84d514ad17560628aa90b06031c3d085970ede118c26580c51552045435f84b709aa451c52c816f11960f3449c40c7916e118c26580c515521afc3da80c710f217543e685c710f621f447087dd0aee0d843ca8a928f9b031455485a315250bb601b87b5099614bc53885a31196171c1b082ec8bab22dc49040c7818a2aa414987ab0bfa180c36b83d108c612dc45b80c515521ed426586bf0bea00a400f80170d66167429785a30b8e21ec43e88e10fba44d43c7870d0baa215c0b794b9228e031c0a0838706f2226ca1f83531466202475387cc90af031455484cb10ad14be2978ac4916f118c26580c51552045435f86030bfa17d40b688790dae12dc3a088990d661f2c45b9147030a061c460819b118e14ec2e491551151231e549956f128123062318879096e03143a087b0916f0314554846310f212dc3a086bf022a180c44c85f50d66132c45587b091632904aaf8ac491571f2c0cd889b1152171c2d185a512b522a643d887d11c244d449593c70bce2b1244dc00307160de4140489989aa295243cc0c510eb0a4c554487387f60fe42cc80bb0955118e0628aa90d7e180c2fe82930dae21942318abf129e4f1c47487ed079a031455484f307fa063c08f9521147655d454c4463818a2aa44328293022a118c52c87e312720f3446585810f56295a432c3fb0b76036c260485b8c0617d41fd83f9268212ac25685970d69215e3da85a31196171c1b083cd10fa23c47ac893a85271e94149485582a64102149c8310b7a1dc41fe8a3b10aa0a4c39185450a5214ac3ce8a55026e2adc50b8713100a20b43dd88592b1629b242aca3b10621eb42bd83df0b7a05bc3b885fd003e2a642d0853510aa1c943ce8ab70b8a0e54402887d0f7644d4543877f0f023a9c375845713ee42841a791b1058e4cd242ac83107be16f4014801f0282066451d80db056a2742420d5752266506a41fc35527a520ee29a95928b9f173c5078127126520e62bd87b502da451a419c53b150d20c62df87a5035120be2688a6c902f5654a4a4809924a52544fe4805806e24823fdc8fd006e27523fac5b9003e0fec01291f3097d1f8e2698a548fb30fe43ec93db08561f8621c8fc28fb30fe486f863721fd1f5617281070fa91ef629a87bd2ae908be29a8127045d1f4e8e883e28f5b05bc3d64095845202523e6c9e1133239cc48147b98f7223c23e5c5810afe29c23e4d17518d11ef68c085c28f7705b42cc91468f7300dc4aa47b58b0615fc48847ad8ee22ef23c6d49510ca13f23c5c1630fae20ac1f147578eae432c7de478986860f8a3bdc11903111de63869212881700a400f83fd0a8a102caab4767876e062238dc3a50e351d6e38283b105f51d6616383d925611d5e8688439088a43123a0c76f02da166c8a3473fa29a05e238dc2c706960bea389c395276d1c468ba85c88dfb03240c646fb8782384a378c87d0ddb44d475344f38b3e168c2d285a109e51a8e1ec93fa8d0b13442e34461820e) (q (ReplayFast.packedGroup 6 0x262c2c083950f021c4c1f1869512d20d0c02f90a112c900be01794d1110e1f1443e91350782045450e8581072a4e743c083e30dd61a541a18da313b504563898ab6806f00dc01787fb2afe249447a8e2d29a2221c48487c50e25037e2d1803713a2037c43d913111c224840178741130e534450b8e5923aa2a642db894e81bf38b42e4857d122e132c439882e818b38b42e480df0f9500de2df8017264900a61c78788804b1cac41f401f8726131a00bc115018a00dc012802f002e48ac0d28599017621cc25c821a802f045401b802f0c0617f42fa8029003e005c1fd860729be132426185b309aa04f4044894f0a162a6452a812700fe3e0208ac0c5006e069401b802f0c0617f42fa83fb0c0e05b40c094df0f564f5454380c5155200dc08a87cb157e274454c852d030d060601283a7005e180c2fe85f50052007c00b860707a2097403487ab0d66226c140838d269e53446de82d2822b031443a40378336248401b87ab156d037e2658872806b0f3c01a406b869646c2034c3d122bd00fe2d18684804b00fc0128920807f03145548583007e132c06f887d0fba4f7c03487a100d626f206fc0c5155201a401f84cb0b8e1724295853b0f421f32034c025100a2ada01ac34b242500963d580c5007e00d401287bb09aa22642d98549022900960628aa905262a3401f84cb00d2066c0128a870a7617240f583ef10fa44d40c38781073e264a012c3ed018a2aa4034819b07a200fc26d8017004a030430185f50d6a2a341d484cb006a00a400f83f907fa078c929818104aa11ac0f9852b0a8a04ec2e4887d226a173c4958fe91f42037ca9a4181802e17d40f381e300d20a4c0b684cb005e182c00f802508be08ec27982a7054a171c25c838310f621f40c0840b05f644c489a86eb125647a421143fd818a2aa41498069007e136c2128017004a030430185f50d6a132c014801f07fa115c4c38679049e0bb40f9845f027613cca9085c71152173c7f4907f1d66419222bc01f002e083c0438457212208c47d54457844a089c7df4423958a2a7c202c3cd1c390fbe4de82af13ad0c562c0958085db0fb412b41bfa11a089411482112159061e1e5894f0a161922035c5a30b8e21f43ee93f1136900fe01f86030bea0fec1fc806b10b5022e63d85c880d754dc3d586b4807f0314554803f030e00fc00f801707f206fc202910121da01ac04582ec80d70d741fc81bf080a43b48808315007e01ac12182ec80d706fc20290d907f243b421184090c46083c017911b220242f4035845724c21ffc3f9935d07de400a22bc3f9037e10148769101007e0bb2211c1bf080a44041fc90ed062a00fc74682ed9fae10b417644058c0617d435b43158c0617d435b81bf007e0fe488090ed222a10ac176ca47133a005c01280c1247906fe3d58068807f180c2fa801707f20094212803f0d6e0bb423483150812078c11d80c10846101422b90eb037e4002202c02f200a09cc20244578c22005c01280c114da26d40558ffb0d723fd2211c02f07f2440488d90ed222a54f485e4405805e0fe48778017004a268424780c120090fbe92884c2862b1eac1fc82ed08ca180c2fa86b7007e01a488090ed222a1d843a990d907de4472176c6030bea1adc01f842507f21d742338e8d08121eac03490ed22221d7c3a890d926f24472161c5a327dd06fe30d88a0807f03144178aa8806b00bcaae8035022a22643b786030bea1ad401f8035022a00bc2118069058501860018e9f1d2e13bc757403f8ede180c2fa86b5007e00d400183790ad60e1c1fe875f0ea21d1433c91d30a3e13540348ea91e9e01840df403f806a045452a40358eba1dbc30185f50d6a101424182ed0ac60fec1fc84b108ae20e4241800307f200d4a078e96806b000c017803f006a3cb474d863d011900fe30d80031ebe3a947558271062900d600f86410c36000c046803522ce083c11a8e8b1b5100d60018035007e36a4a7a8e3a88af000c01783f91e523da47548f0b1eb608a432380410c4610ac8b34423802e009406044058c061dbc2fa86bb00060fe40348f291d523c2c3ae87610ea63d6c7758f6d07df0b64a2f436f8f7e1e0218cc00304e21022176c02f2ab9017e1c5805e854310c42258fc0853f55942044275955203162ee80c48443161c26f810911b1086e00f8057228e0de41c5800304fd07b6841821b1f4907ae4ea82af137106fe4be89ed037e26a20c3c4d109a6291a0b4c4cb0d7e557a0a2c3c71195031e29d8460811b1854020822922cd01a622b8ab6805f01a443a802e80d300bc06385db0fea174c3d6402f8d7e180c2fe83fb0dae0a2c0c38865005e02340a2826b10e605a455485af0b220c642608695053e01a4016914682d324844a78abf079a160c4654145811a17f430186d7030e21944a78abf018e14ac35f83fb028a13042d791c31551023630185fd030e0fec0468145098216cc54c86d710ca253c55f83cd0d7e51749e34145805e061c30185f507f60fe425e885b2a6e1d0435a408d8bfa180c36b818710ca253c55f802f011a0a8414f942e811b21cc49083fb07f2234426084a90b5e1ac45548ab706de1f8a034c00307f23b04ae08eff1e36102432782110082188c444402f818e1774017405f80060a02017c0c70eba2aa4417808d05da180c2fe86d7030e219414580c70f62) (ReplayFast.packedGroup 6 0x79c27a937d00c62ebc10dc003044e08c474941e78caa0e2c1c082a504ea1dcc3ba81c10a9d01861c5959f0ede1d4400187750aea0de42b5889d00c21acc35a827f094a12fa030c38b07020a9400183790502086c03081e68383005ca9981c085b73b8c76c84431b610a463ba876f0c4a1aca139c33f17d109be001826f1d263abc16d8e3a84df47dc16c82dd1c85087631286b481c3024498680e0835f35745958ccd297e352a070c00701c21d741c08387035e1d1419541af8e8a01bc2b5857123be004c63740e18eba1d140038381070e0cb4070817d8caa090ca1540e187160de4001800701c209fc3ba85750ac61dbc0d7806d011e02241078045009205f473584b10cea1ad20bec5710ac615ac2ba886d00060e1c1bc82f707020cb43b784ab08a205f443b821d20ce3a3a10ec21d060e0c2c76a417d996a2c3c61e8cf319ea05f467d421d9cf638e441a8e7483e308941088eb4835f0e042b581990ae2001c07085750ac606bc436845b045506be0228089003601140d78118838319bc93941af800e048e0018379070e03ae3a882f881c315d42b583810ae2010c957808f01120074037806d03320384290874501d605fc52881a481d70e041c38329000603ac0918e711cd20b5c71c41238006048c0a88e5305ae3a7a0d6c0031d620b5c732412387160e041518ef51c363b8c75a8509051e320a075c003070e0de417b8381065203ac77a8ee31d6a39c42848311197103ae075814902a2394a075ce3902ae39ea070c0170eea0e1c2b8874a8123001c0018379070e3b9c04880e1049e01c4075812305ee4b2c72b80031d4a08941c5857506f215ac2b1876f0ee215c4700827f10da09bc0e08c3718722bac3fb81570292041c2c788bb1e9639fc2ee83a318663d942d185c510fa44d484e86212355048e048800301c24dac12740eb8122000c070824f00e23a9477382d725b2395a070c08f0123000c7528ee7044a0de41c3825701c20be47b082d9179213ac0018ea500762e94138826f012103866e38ee70ea6292a048ce01107a3d6a046c0031d3e09c476891a08013000c114821d1d1d001e334800700124a5c0488008806708a41088ec88013001c3af8003011a002420480ef1b51002600484b30452382444a88930fe647944388001006649ec6dd408d8006023441e80e1081236a40758de481c309bc0f88df8811b023407780c3800636a41388dca811b0c6479f40638006018c1398ea880c709c41378e048013002479d403b80060e2c1bc827f107a017a003c75f000e3cec783803b00120e2c1bc800304fe09ac752862300820fbc764821123c21fc47928427256d00ee3af80071e0e3cec1a5875f000e00ec3b080031d4a089c6e3820f04223b249718e5700e23c1c7a584f118ae09bc9658e0080771d7c0038f071e76000c75280e11c02018c004c0ef1b8d001e01d8003000e10241148eff000610243ba876f011a36fc22280c304d617c47ae84831e8a3aac8bc88951d960022061c4450006102402087750ede114c43884830ff21acc8cd862d1e8a3a8c3b08f36811b018c001838b0aea0de42b1876f0119001e01d8003071615d41bc85630ede001c031808d895622ca031c0912595001e00b875f0076018c21e861500061dcc3b780c301de36a4114808d1b9e1b146ac8dd3000e3832046c0031b5208a402087750ede18f4976808d112a120c3f9805b04d61aec3168dd3035e048a061c00304a2030c0778dac818710f410e8bf680c7000c74b80c304de37c40d6806301de36d2031ceb900063a5c30b804323ba018c9888e1e835b000c74b80c304de37c407783ef1b69030e0018e970452030c6da844b006621c43f98e0c81870e2c1bc8003052209fc74b86170452030c78783ef1d7206b477d43ef808656b2061c38b06f2000c13f804307de56b406143ef808615ac3b78771001a4c4435e40c39d72000c74b861705163bec8ee80c285230fbc62c403b8ebe00ec783829107df1d84743429180063a5c785827107160de41408c588077158c2ba84a90ebe000c148861b0eaa18e41f783f90076102418c80410452379c438403b87f2000c21e82931d5e00ec3b08e9e87f3000c1c5837905023a9479d8271091231542138f2487df005c2b185750952000c1c5837905021dd43b9863b0c1a0fbc7528f3b04e212244cf43ef836e18fc32183ef1d82122452243ef887a3a1c3a78f46869710ecaea42938c36010413894128523000c79f8ea91eb608a421e8755002e3d6c00187750ee618e47b682910c76190c30681b71d990a460018ea9008206bc3b08f4e84e709cc6f24275800636b46d48dcf1b960a441388c2080c3086c030827103d61284766406180063a3c0308291192d086e5d48c5700c207ae10882271b59079e0018ead04e23da2003c04122f21fcc00386f7038d07761a1884082ef041c0bb41d5802e0a1414080972321061e00b83d504ba0b1c85092df02e60ddc101802b286e52920c0c38306ea0bda08ac1dd03a900de693803681bf005c3188c5c818b005c0e48056806f34a42988d30805f0b1c9b7401784ea20cc00b8a3b005e0a4c55f402f805e0ae44da402f8782005c15a82bb01be00dc0b683b3018a21f444391350f8a00bc4b089d50b020e549ce878107c61bac34a83431b462702017c8870f8a21f489a83c1005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60008747000e000c01c80610cbe0164127805d011e36b421c8ebc80bb001c001803900c2197c02c824f070e0e04195808f00ca01746d884391db5019600380030072018432f824f011e01646eb84391e650176001865f049e03b420340598072079a020c5810b460dba01ec04b26f500e6030865f000e000c02c8257007a00e49468659023e0104a21876f17f2000429585750ad6017406484bf0bb22fd42c093e503262d2202ec0610cbe001c001805904ae00f401c928d0cb211ca01cc0610cbe001c001805904ae00f43ba85750ad60e043b88387007201d402e405980e2010401e80070002000c1c58379070e4b2c13f92d905ee01643a9826e80b331e41578c2a808300042ee80010e8e0164038803d0eea15d42b585630ee215c4020805da866132202cc00700c2000432f80032886095c25984eb0bb2000c1c383790ea60be43a3856b0ae22f3c02c826e80b7161c46c403d807a023c0008003070e0de4003875305f2018432f9443179e197ca2185dd00060e1c1bc875305f21d1c2b5857104de2fdc2758059a35e152407a8528807b00043a3800700c2197c001838b0aea15ac1c085630ae207d412b803d05521774020d2d9259621b40d2819329e100f600b87730eea06dc0fb860d00c2197c003800304ae07cc0fa838706f200043a982f90a5615d42b585630ede1dc42b886bf00ce00f434a822b0996176404492d909b6010c137886d0d5e01046728c37161a0b0c66f4041808230bc61c8c271866161c0a24041873e01042c0808a80832644584403d80c2197c003800304ae00043a992970c7100ee02484148003000402081c100c2197c003820f288601c49754039a68a0cb41024001802e00e4020803b038206dc030865f000e000c3ba85750ee615ac2b18571000249ac320803d00b6017432d860d0dba183c137924300a6224c8f29009084239a402c8065041a0c9c07a8e15242a460a02ec0031d261d9492c81571c75016e0e08039000215c42ba80030ad6158c935803d000e0184020803b0cbe0de41c3805b0e1a147c66395830ec9016e00b81c1007200042b88575000615ac2b1926b007a018401d81b70eea1dcc758865b0c1a183c8f7403d8006140c28285071d6201747344001802e001c03081c1008200ec0db80030eea1dcc1bc856b0ee20e1c2b88617000218cc92c860d05ee18ec32d86670a3e22543f9805b1792333466381c703f600f465a87191cc9016e00b80610c2e001c0e0803b0ee61dd40db8041000218cc30692590cb600e402d808d0a0a47ba046cedb05ae392a02dc1ad1de9000600b8061000e070402081b70cbe1dd43b980010c5e183432d87648003001c0308617038200e401d865f00b63bac7948f6d0c82490c16c889511261fcc8f28765038e40240008e830842140c02e405b80060e1c1bc800705f2018430b81c10072010401d805b018609bc320924300a6225444987f323ca0714804808d1bda39c4070c0f525e9023616c81591d1202346e9405b80060e1c1bc800705f200ec138805f185500e6020803b00c2001c00185750ad6158c2b88e9f1dc6185c1168f21248622543f9919d1ca649647aa80e126b6070c01c8dfb107a046a020c03b00c2001c0208f0300063a7c771822d0c2e1dcc3b78f211dca490c16a80e1112a1fcc02d870b0c5a046e1388f4e808300ec0e08061000e046c30b80411db23bec11686412486225444987f323ca467480481591c8e39d46da8045011b01dc044404180823b6c11486410c2e19f492182891b6222544498e43024647940ef40418c2e08b498d808d043619f4797821d0082185c3b9876f0fe6016c0e382d50e1618b41388f288437185c3b9856b0ede15c46dd8dd31dca490c16a889522f21fcc755805b0e1618b439e8dcb0a3e375c34e85051aa10236116931b0c2e0234797821b043b2254616873d1e65086e41a8e4b0246054473b408d80e208b441a931b0ee61dbc77282d525b2398439e870b0c5a0232091c0f5008a159208dc0030aea15ac2b185711d2e49ac32080031d2608cc33e82891b524dac71d408d9cb6399431f8292807701848d0800700c20704944821b0dd6000c309803b1d3e08b40708f210c82379c79084310cbe38dc0018e9f011a070a01dc21b0dd6000c1c3837905f2113421a84471d36048c6dd8f1b02363ca40018e9b007609c461a421ba512086c10e8275086a111c16e82db2b66468216ec435002e1dd43b991a11e5e3cb4319920685b709d421a80030c7a46847978e9b24b208b47258f71233e467213acf552342005c0018e9f045a185c0db87750ee618cc92c860d1ca618ec6f3919c838301840e081e7043608766e184351b75086e22684391e41079e030865f000e000c0e0825301da2fda0e0c0070006018432f93088247038421a80c281c33b8c16c8f5481873cbc16c8eda81230c2c7364061812203843ae8773000e048c3a880030eea0e2c1bc81c100c218a4312828100061dbc0f380c3043a086c74f8eaf1d2e110c350421d8ede3bc416d86a08437086c1388f4f1e163db4221937884372ea45d282d91e26110c7aa40c383ce000c6d88da901862bcc6e941e78006086c6d882251b5101863b98775038201842ff867a80c3005c3b987750382567c3b7860d0caa018401d821d00760e2c1c08655054a1dcc3ba81c104ea) (ReplayFast.packedGroup 6 0x2652252d495144d10e61cc94bc86ef237c3e28028866f0cec19f89dc85c3005401381bb036a514215ec9f9068628f211ac2b71361061e19b82e0824707cc8d8404d9ef63ddc7c280e91fc900f605580a915f500b614583e104d601341bb803d07a24b7c12e83a5070a080c0d6823505f60bdc0e5875102460ba40da81870e7a00b430e947708721b5439e86bf02da15b41c2857302de0e9425282bd16a62f846078f3d0fd21e0c3d58c16887315b42b9851f0bba377a15ec73d0ada15cc0b78565168e1c645a787530a3d00b630e802d1baa3d8c7988ef30872190445c88970579159635f856d0ae61ca4a4c811f0a5217346ff856517bd173660685658e0608a2252cae9158e2b64394812b023e14a4571404d807a0f4412e83a522ae45042b2804d094915de2c08b3e839307247ce906d02a640fa0e4c1c91f22053482941c98292051c7dc404d87a20e9411a856504fa0bf412e90930c5a00f402685bf00be072496f81ad016a036c99641c984fa0bf4316878522ae4b7c3438e490d66077c05d81a480bf0aa408d82a2809b159411a805f009a09f49c0404d87a20e9402f8565007a42848a0825d225a36f49338787009a408c2cd81c880bf15941e8803d22820e948ab825d00be129689681d9009a0b720e4d21f0032522a02fc56507a209741d29093007a455c11a92df04fa0bf43168577017602cc05c84a7094a1aa416181ad038e0ba408d81c90ca256a4234828d037e077c053805f0bba142a2bbc2350aca09f417e862d07a200f48a0825d25be1acc2fc8687224606b4a1c8751100d159601e90a107a2450412e83a5229609fc0eb856505ae034ca454565874a097413f83d1007a4a6c318909322ae08a4915807500d108d612e803d074a0f4411a926d06ee0e3202fc05f1691142e27b95850d2e0e2e2768fc0846b0f4401e804b25be498a119c38b046a08cc1188fa8846b0e2c84782351f490e2e1128fe280bf2fec5fc949915b900f61d283870ede0e2c3ba800300020be417b803d00be09fc316817f1c821d4c3a886b30b9a1294285406591de50bc493403d874a0e1c00182f705f21dd41c5877307a2159401e82a905461c1c0324565870e0e9400182f90dd60bdc3ba876f07a21d447ae870700c617342bb8111021e173c0db85648b9f0e2c2e782050545173e3ba87730716019410282a88b9b000c3ba8773049e52ec0fb80608aef040c3b7857724fa510a2bbcbb125ba2b4a2b2c1bf12b9142e93e846e8033006400780be896716cc01844579bee063a222c58d015255e2210c7690b0e2072205c457084233bc50982b505720aec6428c4317ba0ecc222840b084206a2222c25d04fe073434980db07b60aa406f94c90889115e205842108ae06a222dc4d30b91115e0bf8183081634342108cef02da284c22b81950326116c15a82b9057632146218bdd04ba45f439a80af016a0a8c35f8d01011a07d42bf81412abe03ec9128d1288b705fc2058d0d084233bc2688d010e6a116a22bc42119de38c42a7440b884233bc259819d0816174428584568a9f0ad4642450b96ea284c15a8c850a16177c297440b96ea342c3d1840a8a5f405c261811f0d7e1ca2285c0c905e21c34292851f249a03f410244b38b2a1084677816d0a56150c2a38d0b1a0a33e426f807f033a17345ba81672aea16a409387e90fd644d43eb955902ba0cd41a181030f5232ec68883af0ed2161c40e847105920bec375939c8843066c5ba81a11a1a16943d28d13079a12cc210887b2262238471e8e1d031e399c9e380c91a16047c23944b389a2340423c83cd0b4a132c25981911c3a032468585b30d7912ce2d291310fda21ec47493c70d7e515468584b309eb14d42e244f38a8a491a278c5a10745108621085c889df008400d82da89d71ccc3968060899b14d46fe44c78b4a4ba225ec479076e166c358902301763d44728916e89731ac47a444b38afa3412254c5a30afa1efc75344a1a5fa13f2247c3c10051037e12e82a322aa037c13f448984ba02bc069939a88e71afc38693e088c30e4c39f801e88b70ae462144578f46344a229c3c108a30e3c2c794bc888b00ac1028c5a884751f40c744218a763412205c1271a261dac2d481670f5e1ea46778d112aea34142c387290fd2137c35f881d08e217442ef84be880f28bc172410b8b12042c3c643fd824e1df213dc6cf0d92018213cc27904f60e321fdd18b248d0fe604b804b002d03b62fc834f058e17ec2f780ec87df19447f643a38afa17121b7c7db11a60c621a5c40f016e12aa18ccd9f1c0e028c34a8baa86230f3489888e11c7a1e5406486bf1ca90c3e26f85a10a250c361c3876f06f2000c17b870a8617013c720841b0c661e1a00bc017226d0b7600b8e2685b7005ca9c42d9802e563216bc01726c50b0e00b91708527005c9454289802e0c3213ac01729b509c600b94dc845b005c4d64229802e204210ec0171291086e00b8f08840b005c97041e7802e49720efc0172429072600b86ca838f005c8a841c5802e449a0e1c0171145070600b872e835b005c1874123802e072208dc01718b903b600b8f1e8187005c6d54091802e3c32046c01727f1022e00b870880cf005c90c4065802e481a030c0170c1900ae00b802a80bb18fc309866280b3011c332403996c2024475a400780063bd475882d91ee9)) (q (ReplayFast.packedGroup 6 0xc32187c52d061d09e60018278869716641a541dd871e07720bbc58902ed13b621b84ec8adb10f431b456586f6528a277c33b244d07ae80781ea894b01149954407802613ba035c3cf00d5038602580e087d70d3c3ac43e988162c5202cc62b00b10f963548fa6870b000c734431982de4e0a10dc0b504350b860b88fe085930ebc892422d87aa08b213ad08928d907ae32c93a483c30e1416441c3871e4ffa0dcc3d904e906de31294f280f30d3c0e140658c4a369a01cc3c5280d00ce06b8078804f134c5fb40098fa61712003c033000e0b841d39553037206d413f83e9156606e40da83a704fe028caa98695132e2472003c033037206d40039553225a0ed41d981eb007228f418c890a800f001c004802680af1dbca7440278d2a00cc30285f700ae0b8451e80270d65015e34a8033037206d413f83b507660eb451e890b00ae2772013c0a30176265c4854007804e00cc0dc81b500ca05d400381b7147a07843f288df1c0e1a5489689dd063352fc51341e18b1e06e40da8d9f1d7e028c8a489dc836f4ff40f040078ede0c64003406585c200cc0db81b9036a0f941e88319074e0a343b8889b04fe18142fb81b701b61acc05d806487cb009c01986050bee06e40da83e51215009e013803287d302ec30285f70d65009e1f4817507c2009c0d543e98c0a17dc0dc81b505c224741f2c3b32aa609fc05d86b287570f741c643498b165402108c58d2af107b60f68211044e3eb218cc3d106910b863d4876f00660ed417091570692069a170c3e705c20f6c0048a3685c31ea40d440238732229a00ac5410a49002615a89cc800f0054011800700120c6405f4007837206d4003856d0011001e0dc81b5075609fc00341eb807227720ddc7dd10fa133201cc91d072607ac2c18039151227e4a4a87dd10fa566454d81bb297900e617089e30072172cacd87dd13d220a443e8713017a27642d285d912590b86a5f85830072172c21c87dd077e0eec43e893d141213342ec8a7683d7009c48e8aab13de52fc53e4027804e0f9417083ad03d50f9648e87a307c906ee1df83c10776254456081bb14310f9655d8335078207c4541410b89be042a091c34d02450de617c830105ed0dde45686c686730ddc1b49160857b16948ea4235a27a0f8a0f8c393080d06ee1eb81b7037604dc39b40eb8b461e5205ec53b0745018e1d79590807317342e94033800e002200ec59b0ecd00260f58a36800f002400383d1046a257c157895c80130d7415e400787da00cc00e8007001252ec4c240078c0a17dc3b786b5000206dc00a81bb0ea21d1433c832b017a018c15b896312ce09bc00380e1007102f60db81b5132a25744cd833903e23a4a019c01d06f206ec0da803306b203aa019c01d001226141ab94ba801306dc0da800900663a9200ec3eb037206ec00e838c80af163c3e18e06803b005400e802302da02f402b4349837206ec1d395532a820e3218cc6b1076a554a109c6b3050d07ae15c89b0830f1f7489a83188227062c0d14027804e00540c381a1022606dc00e81b50692278c2e681eb057a258c043807d1f1e3e2c1098f8c83d7005400e83e506ba0fa44b1808703d50d260138015030e068408987a9003a129419a83e506ba0fa41a980870aca04140f5898912ee0d244b341eb836e06e40dd81b511ee0e340f58e3a8acb005400e80870bee182438580270226244c49188f30b9a1bdc30544a58bee18243d4870b004e0054089801d057a021c252891311e617342b244a5802a007415e8087020a15944c48977020a005400e8087094a1bdca8b854720ae056482f4565836e06d41a281ed0422412a252c015003a021c4bb897100fe545a15ec1b7002a00740da947f2975061e0c389e3030e1ea415e84a5033a1e8c544891308a62a3a252c2bd06860e3c0c3893d036e06e43d1941b151e209c15a8be9138e17fc50443378e920cca15eca27030f1ea42fb81b7002a009c30481bb0e1604642eb8565034612940c383d70f46176415e8587066e23fc4f489ff2372169c3ed846111c20cd49e893b8866f005400e83430dee415c2e78355010e182c47942bd836e06ec4fc82bd12462a6c1cc853105361f5408f807d06520d544c441878f52175c2b281a3094a061c2fa83950dee23fc4ec91b9066e524a2fac7a91565061e2fa89f91246061c50c45f58bea4b7447f45f58bea4b7448245f58686179e1609160894b27744858a3d094a162437b87df10c64f6451585d914060cdc1a445d9836e06ec1eb81370e560cca2b2c5d7002a009c08c85f70c121ea4385801d033a15942fa8a3d126a1bdc2ec85e7208604f42a1872b20be14f45108607010e25ac305c07d1f29181e1aa86038cf21d922f3c1b7002a007408f81271456150c969905f06aa053c2f345d9926a0074013813b0bb2280a2fac5f512a2180c3d18ac08c070efc1a1838f036e06e40148be9056a209c50c89d30bff0f5440645f58bea1e8c4ab85fd87820dda2fac3bf06ef0ddc75345e7810e3e522ecc125208515960ce87a90ac9175e3d485cd021206742b2c9dd125a27e42c387a313fe0ad44df8565072a06dc1d99553285e1a541ea87811c8a27622e9c913020a278a2e7c1b7209e06d4824834320ae0d54108898908a626322e6c107021223fa2b9c07f282915b61da827e894b129448545658572) (q (ReplayFast.packedGroup 6 0xfdc1f9811d123216842be84f110f621f443388610a2613ec27c812902060424375890712021c6c0d5411d823a125c1e18959000a2abc2d0858707ee0fcc249851109e22804386887b10ce144c08f8129143e0f5c1a792128787161c00283f707e60f0c4a385a1092613c4497887b10ce144c08f812907d624c2288c3f707e614448bb84f08787066c2c3849307e20fdc1e184fb10c221f427880050c87198c4f843c38b0e124c3b4800507ee0fcc1fa864313be27c41ca85a107464d2443d888706d6219c3e283c28c87198c2d086430745198e00280a68c870fdc1f983f510f6221c433881f0f8a144c1b58365023e04a40a483e307d6281224bc00507e20fdc1f98aad158616842be83a310f621f443388610a2613ec08f81290212286c1f589fa823b0fc41fb83f50b360edc08685a10afa1e744ac811d09f613e408186eb0312175c0cd80a30d2a290c1d1887d10a6125c5399023057226ea08ec86123d904360028aa6801700141fb83f502ce04742d481270cc6043443787c10fde002c0c7836d104615f45578a310f422ab2311c3f707ea1dac2d3881e800b1ebc0028a38889f0fdc1f986428787144c0a483e2862316bc06d862281c700042bc4005800a294c071819d0785038e3d18abd0782038c53587a9156a0e541f0894d034616ac13982b502da28544e78311104e0ae401489b300f227d2071c7a301c50f0e542853d07850bc68c490c32b21038e071844f05e1124e1f883f71d4e1bdc8fa42f18bba120c00283f107ee0fd40ce86850b0a199417884cf00fe199c424885310c2124424984f909f61a5405586eb0206042447c89011e7209d40478fc4889f001422780e30d0b0014524819d05e22452071c0e3150a0014227c53d14a5038e55e83c10ed62a144a685ab07e216141fb83f502ce207c42f84fb108e001452983f301c6051c267844e8cfb01fc7e942f1899e0bc2333c3f107e601fc22743c3923e0f0c54246658786243208ec5a90cc60474aba40058f52001455a45278572268a1e1c3f107ee162408383c323710016333867d0a4e0014542894d078252fc4fa866503e20cfc54b83350cd2285233ec7a3157919a61638a668ccf001448f819d12991996298852e8c87190c43485128a5f163c1f883f7020e0f0c73145278f5e28e2178c3f107ea4dfc2c68526801716ac1e68e1d0a62002a002c7a9000904362d4816707ee0fd429884210ccd038e0b383f707ea156c3f7818e800b00143d18ac30b56038c54e87af147e55d43f587c10cc614c454540e38bbe00143d18ac30a8e16ac1e680158a5e03240c882f10fda1c34474913f09b24cba005c7eb0f82198a002c7a3000a16ac55e40058f5e1e8c33e8005123e002c0b3801507ea0fdc2108a84802b0efc2a387e9105206440c7869302a205fc2ef83f321fa038c7fe400b9486059c1fb83f50cca0f3400a40058f461da40b383f707ea001452183cd0016207400ac8e50fd2399c0c78e1d0e1a047c00a8a2c8017161c51440058f4600142a3810d077e1da40b383f707ea207c40e88270fd21a4c005818e821b161c542400b87e6054482d40058cfa059c2f5800b000a0fdc2f283f50cd21ebc34287e90fd644c43f684210f82209c4748a29072a0efc38984570052055c08686630fa222fc38e93b9152119a62a3814b029219a41f685470296052433481250d2e28145148109069e277a34bc76902ce0fdc1fa83952836209c414881f0842162c548831114b51a4e1ca941a8cfb1da42a3816707ee0fd42c783a1103e20743ed882711a61fa46d782e51d7e1dfc8ea86eb0cfa1a140a4941b14511a1698e818f077e290a33ec1030cfa4c74500871b143d19f60a5814907da19a61f990ce8ccf21a43314665884228a2331c3f707e6049c289465f80fa0d140b14501874a482a27fc4ff0a9a1402329c17f2a0e0462327c1df03311936163834d290a473401545d38ba62b2224cc49925f246ba325c58b007d191e75f94470ca5190e1fa83f71039190626b88d68aa70f549e7405b8a763a9c02d88dd0aa6216405e463f879e39749e981f307061c34a6182a48c7b168c2d28b948c6f398c29d87108c5715fc01f462389ae1af2198c31b06611886284850520d51876028949c8c370dec8ac46158b5e135c97f4613a0d641c4282906e8c2318440828109164518465838107198917d6343938c800f001c2fa43f9800e0fe213dc00704f513ae00384ea81db001c07641d5800e075200bc007002d0b7600382dc85b3001c16c460f800e1b8a149c00705250a2600382888373001c0dc4271800e09c2116c007045908a60038228843b001c10e421b800e086a102c0070409079e00381e683bf001c0ef4079800e01e20e0c00703810c6600383188187001c0614091800e0242046c0070119022e003808a80c3001c030402b800e00aa306c27903c5089610c82251f45182e3918fea842f0eb410b4609823e51d2302d13111c24c749d58e668bff0f6c02b45f7839e3c022fac0d5019e00ac14494ee864b0954023824e86430c94190838c836b06d4015826300ce4b9410445d9859a4f22167c721059e0cb22ebc3b72ac50c6e009800f0281040618e831b0201174e5678ea7159510261e0834718e106ee0dd8c68812b025420445cfa0aa051c7dd45cd87aa0e0c167805e845b0d3c116430d8ee6) (ReplayFast.packedGroup 6 0x9cca698d0a8423033419e8319033a469c06d83db04ba0aec1518d671b122cec60581f301520f04685833f042103ce45285e8800b001407945e9800a21322f2c0050bd915a6002884e89f300143d9447b84be0a2219ec47b06330c64699433997564eb48c943198f5e03320f0c1072529033606684f91b0a34c40538cd906860ce46b940cd9b0e0c642b480cd067a132c2688d6703c2172e15c8c6a83c30e549f387350d2a040c6ba853b00b6010466d8d8903c211ea19ec31905720c646c380cd08f6036c1ed85810b9631ac6c4825d0679172e8d38c6a88f70ad4654431989f234ca0f0c3db0ee24b7c12e83b302de424c10b838d0b7a02ec39a85992576568c0f081df050e11f423d87fd0d5e0b0c03b83188b0b4aec1d782c7069e4ec47f984070526077c89c457b89024d5a2b4c1ab09f313e46c280cd03362ce40538cd9297e35ca27cc7a51b0e13e4066455b89a2359a27ccd890b46066c59d855b10fa13e22adc7dd1cc635d2297c7dd226a1e0c6cf93471c0d033606681a88a4f0cfc8304511800a0e7c43d887d11c244d49e38e672b021e0436d86450c321a6444544ff858e1e0a066c0cd0f4a3622262c53b1af103366c18d87172e03342c084ff1a161314ac944ff8b460d4ca4d887b09f302f46ba40cd9b0e16045cb83cd1952033432484c58a7635d2253c70d092f00d4ab9806a87ef165c81184790d6215e436f9367262618cc8d1801309d10de61d681cb058e0de21f1c0fb07c50fd607d828d0aca0f8e03b8140867b463caaf410d858e0d349ba400b86b200b2002c10d001605d4002411d87264eda086c10d0f4a002c1f1833d023a14bc54843e38f42047455e433d87c2047424b8ac2821b047419e810c828f14ac1b5411d821a002c2c183f707ea1dac0b285a3269214ec25387e51d7e051c1f183cd078e24fc08e89e5141604dc395803487c70fdc1fa810d0016168c2c1876b02ca4d2408e800b021a160c0b283f707ea4fdc43e876b0b464d242e384cb0a5623941b34147821a168c005858307ee0fd43b581652692051c08685a30016160c1fb83f527ee1dac0b29349094e1f94414839307820f8c0ab85ca894f002c086858302ca0fdc1fa876b0b46156a249c7270e3e0182248c47909aa5152227c8e106cd002e005810c87e716dc0b684d508f212cc2bc834b09ca079a1f8c34306710db62db808d03310dae2b484c486cf1e543c986bf0e1a4cba05bc3b7094e39442bd801c816302c405b802a86cb189c31285d6867b14ec3d28a90828f14ec514411d8a6a14ec53c400b801614ec542400b8016247c249810d06ce04742c085a30ed60fdc1fa8491028e4d242c085c51102212c1f883f30336546419e8936828f1dac2c0811d0b460fc41fb83f307ea4d242e288811096051ca8c8a23067b151478e41478b020fdc2d185c5110e1f141fa876b26920dac70993a30bd61794389871d118622bc2f285e9056a1b1a08ec5810b461dac08e89eb06da250c0cd8147145904763b585a3089e297c2c083f707ea12449a485c512860d9443e8041226a1a5434e877f134e1bac53c8581075e16140818f39033625ec516811d066a0cf49d88a0c889f0db4227894286db16042484367892604343b5800b06ce0db44a184ff09210db60058367153a0434249891f06da297c2d1844f94f2161408187350336269c15c8a2c86db13442278a7886cf0d9c3d5891f06ce124c086819b12a61dac288849086cf124c08685a30ed6247c1b68a3f09f229bc2bf8367028e04744a989fb066a0cfc3348a1a89f3168c545858502061cd415c89b686db124c08685a306da040c2c28a84894f014c92c93ad0bad0f0e3a985d686db28e448f810d09260db400e85a30ed60fc41fb83f5078617149a4887d10c2129c2eb86eb09f22a12253c3f107e6129c77b436d8926043448f85a30ed60fc41fb83f307ea0db41858ef726910f0e2be83c30e6a149a2c2c3f107ee15f436883a28af739042eb45118afa2a2a27fc57d14f1124e0058abd09261e9451c44978f4a28fa249ca970e46425415a89ce89230fdc1fa81670b4a4d22245c4e5025e043c95a444f8afe0fc41fb83f5089e124434a85d70dd613e497e85c8889f214c2454005800a06aa1e1c00506da29fc2c28a6486db15f42bf8a5a86cf0fdc1fa8167269104761fb83f50b8a047443d836706ca207a0a3c38f068604761fb83f500120dac1b6934880172a14002800b023a0f0c48c8947028e113c55680050336198c51885fd13e1113e185844f00f6169c00283f107ee0fcc0cd8663146227c41e0838f068601f403f810912fe293433c83e3104e20a443388610a2613fc09486eb1422408c1aa8e8504ad0c2e1db859b06160074029837f083618bc2eb4147800a002c1e18947123204740a3844f800a066c3318a3113e20f041c7810906861e2a0a3c00500160f0c4a38919023a051c2bd858514ca113c0848642889f01ec00283f1033628c403e807f014e25fc52689f108f219e426a8343095611bc0bf876120a1051e1f883f31dee169c3b583f107ee188c227885f028d0f0e08e83f107e60f0c77b811d0786140c00283f30926152478e4493823a0f0c2be85a707e6124c2e283f107ee0fcc43d887d10ce21842898147828e13ea249cf1d08b236da1e1c57d0b4e1dac1fb83f526910476005800507e2)))) (q (q (ReplayFast.packedGroup 6 0x44208dc0330e4616d41d985bf0236149435386ff016a14a48c584e505591bfe2da90dc8d4f00cc391924b0b6a16fc08d86a725b201b435dd18b0a511a9e0198723249616fc08d86691a8646242df80330e46492c08d93970b6a14a48c5856f09c61394a2a81a904f61d740f381db0ec21cfc3508257201d1a861298be28cd3166405d847904f9046e0d483df0d41044609b86f724520ecc0b6851f259e157c0c481930e820444a7f86ff05a6046a2b0c2b51941154635d821c895f0ad45b344ab99a635b402d8d62852b403c14a447389a234821dcc34f0cd10e062af934a86671bdc0d442ad83ce06a214ac2c70665096635786a900c105a614a802a82374cfc336403382d21cd412c80bb077216fc0d485b709164aec156819906fa49c414983b30aa20e046e2859902da11e425994650af210649b3811b0066452c04743b984b205a495d85bf0352122c0f342e78e0a408a13cc73501760ecc0b681d905ce09e499f84930a4a14a42a2936884fb12ac46284ae82d316fc0d48259091616dc1d9856108e606140bf80b50c9e079c10e837b077216dc13e952302d21d2c29286a70396305415d82b319291a9e17f874305ed17b61ad85ec84fb1c14aad86ad0d4e09f424982fd0e9f1d8429242758766394413a474b8b6e06641bd87530ec20bea396c73d0e920bea239c5bf0352158412c84730f610bae1d9816d0e0e0bac99f86b28af7000ca24455186fa076413f4473891616dc00e8705022215442a287611cd6079c0cc837b1d6e11ca2b0c72d0b7e06a437b81930b6e0ecc2a2857b03121584a62473fa7b615b43f090de8af716fc12c81a9032615ea396c5bf04b206a4245813503261bdc39f83b30af606242b087410e5a0974a2b472d8916064c37b83b3031215843a081d70abe16dc396821f0dd31b5c00686e88e8304d40468067014115ee088857a8def02bc37b473f8b36556c35386ad09260074088829300ce4b3c050425984b212f436f457b826a04bc2bd473783ce1c9e27295208e3b157c272877a84b3096436f470989b6234237fd1af008a11aa336c66d0ce6018235ed5871fcd11ce047804c84b316fc0d4825908e6151426d8d430d7a0f0c35686a709261d842a285b70eba1c2437f817f0e9a086c04781c88dff16dc1e186ad0d4e124c384875d0ec2151400e800f25b21bfc02885210ade138ca2a811b04a6085460a470989ca14a235ec12f0d7911ce2df81a908e6154235ac7270a4915462db855088e716fc0d4812f026a1bfc38480b5032604dc18582590b6e1ad46a1871d08e51ad623594ff0ea219b435a471d861616fc397871d1ff21cce29d8d7e8e3b1d243af871c8c9f0f6c327472f867e0d0c65f405b8212016a35ec13503261bfc05a87090099154629294ff0e7a1c9c35a44738d7a34ba12cc5bf04b212f43d842ad826a064c046829580ce49c212cc5a30ed616fc0d484730aa215f42bf954b199e0f041c783430052533c41386bf0e5e047c09b8195032633fc16081c3103207a412c8295055a327a397ce31056a327a239c4730dbd1cb62db83b30992519c24081890def02d404646df8b7e1ec236ec5712b8a000236ccea71a551b1615a88870f8a1b72333c25d0db111ce2df81a90b6e0c2c239812f026a06540c986ff016a1c2400e805105061ab43538667009a136c39685452a1511ce2df81a90b6e1bdc7f783b902d3168c0b486c510f6238423941698dbe159c0b4918a8def16fc0d48e310b6e0ecc29084e309ca079c05a801d0ca601441c1826105061ab424980610dee14941e083cb078e1d845338c7e8a4314843a385288e5b1b5c396806088e71e5423987928e5b53fca7684c28ccf0ecc33347218ec2095a38ed2cf08d65312388c6e300c11bde39393030ded1c2605a8703808a007237fc119005602bc00e46b58d6a175a37bc5bf0e4e149429585452746136c46646e984c20a1a371c4e30dd11b7ea9085290a561c3437d46dd878200a463e46d987665032368c5672a411af669285bf0d7a346a365c38f29ad10e605784388d8f348c68e8ea719811b162d1862b0b8a14ec68e46bd89b614e4a0245e78676179a35dc1e7026a15ee04680670af505060a0821c801f006c00781188ccf05b412e865301ee015a332d1c10cbd17ae0d687ab042106b60d6855b8f5208421f1c3e3054510e605a802a835b06b4333433d8ffa44e414441ad9b06199412e833d04220ed43b786bb1a6636241e081ad16760e4c2c184390bd6336c7a0914b1a16028c19f9578835b36241e0825d042212e42ad8d670afe18acaaf88870d7e1f140148cdb0e0a515c0e5914b06b6101cab381ac8d7706a48d386648d7301f41a281608d6b1ab435380608d2f0d340e582c70d2e3d02358c3550e0a3c62350d4b91fd51a5e0c091cd2882097c087802a8ab712f42ad46678cce31aa19ec33d1a651a1630c80f28c974a148ba864a8ccf0ae4699466599520ad46994663a876239a079c0f3257d19263e785e48c8716042e39173278518ce26387e71d4d17b60e5945b04a5172e3a2867504f63faa18cc5a50f8e131a108cd870422172c18c4445867e111219ec2bb181508460668319067a1e8c2f683e10346033419e83110421189e30c86ff117615a2311c773236517b60ce85ec84230c6410880cd067a1e8c2f6c3950bd70aec6c48b971816) (ReplayFast.packedGroup 6 0x1cc292421b83964ed417e875104350ab601983e7033601a41ac8dc502da0e9c2df80df055a136c175926d26764cfc35984930cda246c14142eba60e06242af92472a421cac3a2924d26564b5a156c06900660d641f3819b0b663714005816d074e0ab4087926d26764cfc359849300c2046c35a8139259e543426042ad8066066c00583a70312157ca90924711a21caca8642079122072206fc1cb22960a0c0c082eb24690376142863104fd01a6019806907da0f9c2cc80bb033605b43d283a70b6611e406e80df040e09748b686d30c46096206fc72b02da11e42d987350b32124406f80010262146432994352585081e395923724de1c2c0ed86510cb21b743b2851925a5076e93786d704b20fca06ec03300d21cd405d800f07ce066c1d3918301be0374369825d22da194ca64825881bb00cc1d3806903361cd40b6800f2306037c1f683e70f4a48dc937901d267e50cc36b84930ca2492c96c83331f6609542658c0906460c6406e40df8e6a02ec0b6800f08f216cc2cc849107ca000419984990b6a4f7432986af23ae124c9f040dd80661e940079183074e48dc937901d267e50cc36b84930ca2492c96c8fb304aa2d4204ac1ff02724b4a034c06909a212aa034c033012a0fb42df80dd0e5601a492584db01bd01a609c806881bf1cac1e8825d074e037c06c806927a60cb492582cd011e194c0e4406984ba05b41d383d10c461224098802b0ca610e40c4827f0ac6076c190822900d1037e12e816d074e0f443118dcd24560a3406f81ff02fe10e4966813103910376019809507a2548c12e87890f4a03742d285c710f644c49ac91d51a1232fc02d8d1481bb00cc1d3816d04ba0f4430e952309120fb43d285bf0d4e168c06e85c70d7e21ec91588e101b2081c26d8545055a548230ec57129b20e32156c545249a04ec00b918509ca0e34923870d0e7a1e4c13783c716d5081e06c85b304ba05b4103838d230a536429042078aea515206ec1450815028601584390141027ea918318812b027c395803307da18cc10383a70b7e16cc06e8323012a0ab43ae861d293e06242af851e855b227c39582330a8a136c047873f193508ce3b286350e11025639583ed074e1c441568233012a54249e580712566491c21c8c8e81bb16cc3c486330066328c374809f07da0f9c10395230b7e03743728679047a092426d92d3023e04e4098953508723dea374cb6900b62d7a372c1cd039e000c395820702da00cc1d385bf0dca151426d86e9047607e43d9832d059a04640e446e98a8a4b4c8ef82548dcb16cc3958708813f18cc103809e8d77138ca6c933f00c1081e2688ca083fb124c372933e83cb02240378524813f00cc1f686330f1205b43d283a70b7e027c19181fd040e1aec7d9808f008e422c995854503ca01b4a9092370acd1aee3a286bb293907f61f683e7074e07f43c69021046507f62d981bf0eba1d443a281fd267e1b8c33684db011e0a7a191cc071766016c5e0409f8b6600cc1f683e702da0e9c2df809f113e073c191823b047a1ba429585450b92136c43e873f226a327463c8ea7192d1ba62d9846b0e12136c47d820d202d027e2d9878b0f1a027a319c7890dd213446b68b8b1ac618cc66946e9aa461e2401987a5063200fea91863d17161a9c01f887d16de1bb45ce42ad8eba195494692d481bb0e9c1f687110e5605b43d281f903f60ab406e808924961b743d940dd816a037404280450dd2136c8a18188855b0e9c1f6871103f21cac1f3816d05da1d7433c800109b61eb43d9832d0a460b3415647b38262019c19047ad816a037402647118e561074969827f027204c421c4709aa061d9235dc0b501ba4934028818924961c22191c1cf039a1aec3a38493267e536419195208d771c4412a87ad0a8a477c26d944d0d751eb63b2870b09c6491a388c75d0ea219bc0fe933f0e2107f6a6c851e813f51bca1082570bf617bc2fc865903fa1c2c359809f0eca4dc4141478d8eba1d1432a951b0a491e2e127824d0eba1d1433c84db289a4b1231ec63d0b8e21ec89884c717211e260cd80328a73168c2c18539102d1996084853b0cca170a3becb1f1a56398c69d447588ea02f23bdcceb19d2100467342bf8e0a0afc3ad476988ca012423647678b6a08123acc2b505762efa3a5c2b516011d0e56884c716091d0633a94e48e3b33946c0949516851bfe7b782828d934da414145ff84ba17fa353cb9516e2016c5d046a1809246da334c1e702d116d60b8948687030e0429193dd09c609622a8cd09083e2e52019c0332a59145e29d8b9082d305a4059802a87f354347f581e709761b2413d84110cda1192143cf6f275a0a1a183d0b9060e43521f9c26105090eae3b8825d07550cce3348734855b10e438e42158b320fca08dc28505060144033411180e6460a019c0330b6a1c8c08d821502220ccc2df873509b60ecc28f82ad09ca462c0398438866716fc39185b529fe147c19980bb07f2136c8c5433381ea06a40c983df1fd615448c586cf00a6136c12c9366842b00cc08d8111076616fc10a873509b60ccc156c18911a2064c8ca4215823600cc0bf81110b7e06a498b80f50a2e4e5c39183b30b7e0f7c7f5875d0aa204dc3b086cf00a2014c4468253042a0a0c013827f0706532c12c84db0e7e1a82088c5bf0352151439185b507be)) (q (ReplayFast.packedGroup 6 0x11fc24084c328660db491b841300ca023c039cfb30e7e026a032c1cd049d013e00b85bf009e069202ac00305d9013e02780db0066013c1e885b7033238841d3825d02de002c30e922b0d7e0fb400b87ab00ca2cd43d284b3248e027c39e951101c209bc11584cb19760514671404f809e005c996404f802e00cc3d580650b6e01d403987a5074e16fc06b94ff009e4b34845808704fe0124130866d08ca135413a85ef04120fb4046404f809e135423681930e8a492a027c7ab074e0a3c92587450e6e11ac02a804e818b42745a040bf95ca301c31b8c12811b06fc046407580ca01cc019801709661eac3d2808d056632845808caf0c9632b2027c04f082209d2039c065002e16fc039828f00ea1cac92540758b7e00cc3d5807501060a3c33c835d0432093c06281cf03960e9ca9086b507ce1aea03ac35d051e19e4403825504ae01d40e782190e560f3c30382cf0e1501ce032867900660d743d58017074e16fc05f80730106021409c941f0476461c10c87650bf617bc2fc922102d24ebc3854139806601942df801700e6021404180bf0cf20d7412780030396073c06281a5074e16dc1e98199025e07f4033911f0ec902fe71081a480e719e41ae82570966227c2354065806601940398001002e16fc8f1825d074e0a346ef81a502720c84182406580ca01cc01987ab002e16fc04780bf049a132c2d994ff041a0a3c3db86b50a4a148412c8745289e1b247d980b903ce050a126c073011e019400b85bf041a09e4126828f8326069213cc20d00e60194013808f002e16fc0d281932b0e550a05fc073011e019401987ab002e1e942df84db1a8608340d28193017e093612692d5278909367d987450a4902fe05f809a841b0fb401941e58a763522032c07300661e9403285b3041a0794a32420d8066005c032807307da023c01985bf034a04e47108135025e4f140b48fb301721af20f2d2372b3d050e6048b5106322b545e08637180d02fe29f867c81372b745f78bfb0c962fe2046cae517fe30543258c1280cb01cc2df80170066136c04787a50f56069471093c507da350c04d808d00ca567c261408d809a527c14f808c813716fc00b803309b601cc04787a50f5606942db804d1bbe0f9c1f68001074e02fc06f838d028652441b6809b0981050e933800d0985037e1c1825f191102fe71093c51f660236ac380de80e700cc00b85bf00e6478c12e8dcd07a2002c00083a71bbe069430e85b72a22147a039c0bf00e60234036944d011216dc05c8049296e1aa435781930285023603980bf00660e9c04687510e8a19bc1248185017207920c2c28304fe09641c186e2811b01cc05f8033002e16fc12687ab011a04e20a1c6b509260e0209cc1a507ce4d0a046c35d074e01bc98b8089039a52dc127827f0d5e08340c081a50b6e1c22039c0bf0066005c2df8139074e06143a286750cde050c030825904c252dc14280b300e60234292414389c606940c98142830b06140d241db82e2465a09cc0bf0066005c3d285bf027219bc12685b3074e076ca32424d8172093209cc033002e16fc09c424d8166054e0d283e706d904e609c81a4817f00cc3d58017074e054c33a80bf04920934a8a8275a70a0a0a126c153017e092433786750ea200cc2df87ab002e0d7400083a71bbe06941f385b71c42066409a931701120bf4021859d0d760a0c97d85788437072c91a914a817f16fc01980170f560d7426d81530cea19bc05f87451a860e9c0d281930b6e48a429184e303ce01840e6826104fe495c0e440bf80020e9c0268ddf034a0f9c00c85b71c42461c12681cb039a1aec05f809b106d054e01985bf002e054a10cd22d0a49054e0a981a4840f00649654153874e0d740a98193030a01b40448043039a1ad413f946f0706299a0c2c19305da073439b415387a616dc1ae87ab1c42066409a81390112010c0e6828328de06dc80d413987a616dc0cc835d0f56201c1768255039e0834384401780661eac00b40df9fce430c06f807f1f0e3ec47e2828f177610045dc40df97922fec5fc84a917e1027e06e82850bea1aca034c68d0dad005e2d9803300d20d646e2816d074e027c05d85990e6a4aec23c83e7021e49b499d933f0926018436e838d04be019c00b87530a3209e417c40178b661ad400b806f00ee12cca328fe70ca242a47d99586813f01a4019835900160e9c2df819b07ce04e42a287530eba136c6a1827501be05fc10d93b1011e4ef439f8fb3176e027c5a440df80d2151413a8d430b7e136c000803303360d64005816d074e037c047804d02a649b41c6913b1f661cfc5fb4153a762081a09cc033033601a4a91835900161e941d385bf055a02d4057817f260e106c10d81850996136c09c870d0e561cf43a2849305b611ac23f806d27aa1afc0a9853b0b9221ec89888e104320acc6428caf27d62d9a10cd57d0f1e2d4c18c8bc282a718f464082eb024a2d9209cc42502fe00cc0cd80692a460d6400587a500e6491c92584e50ace047c8e484390d7e04e403b815300fa0bac29d8fb104323eea175c63d0aa21ca45b24153980e14ec81881531f623f348ed8f8682a703940a9900c830b00cc1d3835902fe02d4983841b030a02bc0cd85b3001605b4175873d0e8a1cb424982db070e11fc2bc84c108ca14740368d4303910bae1fd8073a462) (q (ReplayFast.packedGroup 6 0x47c2d2857f09324f342b38baf186a1994631408b8b66166c3b7816d07a20d440f9856503fa1ce4045818d261e1adc1b28631049d06362b281f30bf6032425d818d054a047ca3d45fb83e616cc15394ab096a471a045c5d70712022c030836527ad17e663a86431b1d15960f993d30656047c37e85648bb30f54905459da5a233b22bdcb4516ba048c2478b568ad7190c6274567869e4d7a2b1cb8110ba2d6224cc87b10fa44c43ee91d50931157e5d08b9516e2179c5bb455d868251c2008c0111942004400682af18bd155647483668a3302f48ba8e4c889f113c3ed401189a20042239c05b16dd004623980110a3202ac65682238afe088a28cc011001a3082008c4730022146415785518f4a14e60068c748a4714ec6be4519801a15fc2d185c710fa44d418c84f1055e31cc325819b15ed14060bb8c6489e32e749e18b5a897f15fcac983e889572e745b7805b172102361d0808c8947196494641e58a7e079224cc3e91ce6310a239c7ab0021115e0838c6288ab238489885b327c64c74733856f0c110fe61578b5a80670abc63a4011802200cc04d43f3867e0a6a050c06701410f9e1d9869682e305c4a7d43e58c6218320d3c09b034d0e0615a819485e70bcc2bd432d8ad61b72191c52d09e10bae1e78500844314c411042e3801a17aa036c06d25990b3e12e8dcc82470f5409140ed87aa03b2156c5b32585001630c8004846b0e4c11a429f877e115a13ec5a90f7909e6064933d1cf906fe26181bf0cae0fea13ac581072a0022137c39507262cc2134c343071e00220a3c5a511ca1fa443e8e67278e4c7471e85c50e1a1afc08f80c9028d00462398010846715fc2be8d62843f33c49e18c3a80234ccc006809b002254a410f8c8b1926003460d817b0447190c9e1869d0aaa236a056cd231a7e2c846968c510b4602b2008c2330446003413483c10b4600441dc95490b8e221c3e2802905723062134c2230f3a08cc006956884670ad4111401f867e007a056c57f0159088e01981a6843f00cc0ca40c78e260fa2056c0ad018d06de0518176834f32440cac2af189d05ee60d80ab191502766e2870700c1026e15a82b9184101ce149801c80cb010c38140118b7e06a403280110b7e01cc06b80d10b6606ac4488197075e122c1498521049a492c10e855f0e7a52440c4407380ca00442df80730a8a16cc290924b0ffa1b442af873d0f623724ab64073802216fc0d580650a8a37142d9800d032a01cc38285d7013a0c2c2fa86b70cda365c0db940308d501ce00885bf00ca15146e2800d0f621c8c305827b2ac24af2032c5bf0352019406b80d1002200342df81ab1122087c1d7859b052609343829545031101960b7800d0b7e136c10f8065035501a6740817a802316cc00685bf034e06ac0d48073076e01a426d80111122065c290924b0c3a1cf480f868b0bad004603484db0a8a1e742d980110da2492c91b92a10e7a175a008c3b70ede065409781350136088c00882690d221a3c9ea42238056046404c801c813b1e742d987490eaa4b0c64c85d680d30edc2d980651122065c290856f0c3a027425f40658b361e742d980650986462c1e1822300d101ce2df81a90b66003410f854529fe1ec4391852500e648a41fc40738b661514a7f81a90e46182c292827b0be2019436781350ce601cc119946f174501ce339835f0eaa01cc22a82450c7101ce0398e8508d509363a4874e84571d243b092ce843f16fc0d4800d09b61ec4391888d0456224406b85250ec21d7410f422b80ca1ff43b0875d026a087e5d18219849e4c8412a40bfa85a02fa106c0490835082621c817f279107f639894d4837f4cdc0df41c9a0c639bc14041bf8b66130c468918b00d1061644d82e282d31a1c32886d682a70f3c311414382ae3e4209cc1ff051903862c180c6817f4b4484582fc813f40bc0728fb8804735c40118ce48137544430e851e80eb10e40bf81310bb101962d984c309824b3c23f806480e70944ad4918680cb195c3cc404f8a762cca013c77304b2226a00bc55f0aba087a006c017006616fc027800d2952009ca829422804f0f4412e8545074e009c17480892596073445e40278a8a1d84a54875d05da09540e681f50b6e036c7188153025e1204260866909b5003600b804f2952003401983d30b6e013c3ae87610e8e151429587ab002e1e942df8073051e019404780750b6e02e401380bf0136132c980409b8d2a02e401385b70b9221f43ee91350a52138c12c865d277e2cd404d809f1ab102fe05c86c90a41009e23c85b7097607ac2948fb30abe009c13e81c880cb00cc02787610b7e005c039828f001a16dc3ae87530e8e151429587ab0f4a019403ac1e709ca1482032c3a7017252dc0e6806504361a5435482ed030a50cc03d81fb2602132c2e4887d0fba44d403a809f966a026c6be871d19c214e459f409b9c0e1e04046c39b161501d62e4887f0fae18448d6816280e7003423c803307a616dc0b7804f0a8a00043ae87610f56005c0cc8519025e04d4a3384c102d2132c25194b7011e07ac7d980be801b013c2a280331a861eac2df801709b616dc3ae87610e8e1e941d3807501ae0a3c294856f09ca51540f39237001a104c046808f03d601ca046c1d500ca0984a19407580661eac02785bf002e15146a184db07a61d743b087a52b1e) (ReplayFast.packedGroup 6 0xebc0ca80e10159050602e8011004206b469b81410c5621ec4708e592a5a313c0d38cef002206b4268862b056e02ac2cd816d10fa2184429887b10ce1dbc29a857f07aa4ccc5f581f306aa330c2dd8e31023e04b40bd8695092a11c42ac85790a2a1c34a6a84e882f7175c37594f91a550506268856b1a7503864d58ff3045a4ddc17d82f909020b6a056c4d102f6324c1118c1a80bb15fc0088021035a00fc315887b11c2396402e8cef076605b41a782c728824cec24283d7267e02448d8921300ee04b421c80671e82015c001821280bb004401081ad0c5621ec4708e5919de00fc00880211a6e06b4999805d1922037c0568bea81bf199c00382ce815b00440d68535266618ac43f87d700fa38c408f8161068a330a02ec3d70c5621f443084d104d61dac29a857f0796330c89093a3146a1c3438787150d8234ac26f82210cca0424a7c84fb1a762fac37586f90802100c1aa85d709f234643f888930cf2478402e80df02fe03840e68ff11d4202b2070d2332962046206fc01d0e9a411a062c1db023100fe010952c80470f5c1a782c726760eb40b7933f0122484c0968133023e46c4107807d02ba040c9d882f7061a075c0da8f408043004401f85eb00421eac2d084d10bf1008600880230bd60314010819b0afe13aa010c00b06b200441d4816d079e0b1c0cd944126764cfc048803500d601dca199239027a1c6c17b80212a260c34161827728d103160cd8535018a05d425f8b9e818b066c062857f0b4214d42e2887b22622e7c76180c9182a0b3c1a840c5833601f42bf85a10a6a171443f87d7173e049c0b0834519c500f609482a880470044011803d168213446c485a127da0384633402389a215fc00882e30b4214d42e1887b10fa21fc89887dd226a1f5c06f802306b2002c1a98b190e8604a41e982a915d21eac0e58b43018a1bac10d82fd0032531c025814086a7358494281070f563602011c87d0fba008a06fc57f05c614d426885a10b8621f43ee802306a60b1c2bf82e30a6a13442d085c310fa1f745a08d61250a040c3ad8d8e80471eac5a09285004500fe06f87ab007d12362468f7c89571c64435403f833600fc00885eb0afe168c29a85c510fa44d407684f085d72d543218b68807f066c01f800b0afe00442f580ed095500fe00885eb0afe168c29a85c510f6238472c840b002217ac268857f01da2d9c1a985a3002217ac29a85c510f6238407683a902da0f2c89087950e1a1afc01f82c7006a01ac99d8077027a48e4a898407275e0c34a3382eb04ee062206fc7ab09a214442d180df0a022cfc3218af68a330abc57b45018afe168c29a85c510fa1f74054864b27da14021fac0db07ea38c206fc7ab09a214442d185350afe170443d88e11cb2037c1f4864b1a21037e2888535265a146406f851b167d037e1a983a707a605bc163933b267e02443598f05026604b444d8f4101be401c033451b9616088459945198b4615fc2e0887d0fba02a432581771af9144600885ea89d7344c6c4883b173d12165bf80ed1a6511fe1a7870526764ddc048828924250d465cf8073195d04c637593d881db0f3411740ad890a4d22039c3c9045d00460089397015a01cc1a8813108fe0e440768d6e88ff003462f40ed8b46003411980ed0a76358a098c3c10776340a076c009067e11fa04ac72b07aa05b41d7834f01da0b1c6e28567012a26ac0308131045a51dc6cb802b05f2120613182f288ff0ae461f4411877e149a056c0ad00e634821a8c3510b7e02b40d443c38572317a1b2cebf19810ab658d8d25189234742d18518815b1e9403980ad1add0aa603e834102c102b600880ad00e6066c0068c5f0b462cb4597808b27de4fb43ed852b09962384a828367078e3402056c0ad0f4a01cc6b740ad802201cc14585a3001a2e2c5348c5f1ac608cc05e85110f5635b2045d3df18bd01ce04580110b7e01cc2db8e31212a1b5406d84c327aa04bc09a851b0a3a136c23f8481005613ac0569037055502b620880850cee11aa039c4d1015a01cc15c853880e702b415c8365015a15fc2d185c7110e1f14247887d0fba557c35f800d011600449bf8af7055a0aec5d7912b186a0d6c38282a92a8a033c03942ad88161c4c63940ad89a2022c2a8819b1a7a004404580ad0aa20f0c055862b10fa214c15b808b033615fc0088beb004a33bc0a283c70d7e383c38680db27aa11c41564025826e00921e1c19b001a15fc629862b10fa21fc42987d72a0a30ec0a283c70d7e383c3868e3101b6047c09a93d5189611c4240853b0aca028c156c4950d2a0f0c1564565876e166c0c48073020630a419d815e8aa302b42df84c98f5606aa056c0ad0b7e1ec40cd808a815b02b40558223167e4fb42d18d8e815b003426480ad15da192c62944c98aa2168c00684c915f202a40708c648993192c57b44998b6e036c26442a987b60aa49fa8383290a0db21b2c08b06a3541400841fd86a218fa0c6c38900c1022e41884d101162e7c006818d16fe0ae45ad418d801a15fc2d185c710fa44d43d584f0811713442df818d03520044006857f0b4a171c43e91350fba14e473982b7278621ec89884991682363c0458c14831b00442df81a90afe16942e3887d226a00340c682b7278612649e687ab182506362bf85a50b8e21ec4708e670e1a003443d9131263a))))) (q (q (q (ReplayFast.packedGroup 6 0x8405785bf002203340eb821f0816160413b88870f8a1c4c69041b98b7e178a057c1d700ae087c0dc80af075e1dc47a087250d4602b47f58299034d02be02b879d03ae06e410f805700420044108952304ee21f444391350f8a1b1c0578d6d042f1604a8040af842e1a541e185bd02da0ecc1d59155059a02ba10bccd300520ef465041b983720b1c10f83af00ae004439283eb0d460d3c03b813d2472101ca3b870104e106e699981b90f42015a0dcc057004200443d2823304a60044010805704661e9413b887b2262085c0dc8b6d04422e220dcc27710f644c402b80211ece06e2119c7a50465094e2c0952b2a52077466a42339ad2347c66883f11abd087e0eb952c842f2e34aba8d22837355d40398c8a815b0d3c163816f015a085c130933b0e0206e20ebc7a500af00846b782c500ae008400881ad1a02022e29a85a3078e1c64158854d1c25015e045876f03ae166c1db8253055208cc02b821e84670b140108253055a0f0429a85a319a60e3c1a1823300110ab60108d20855300841544253858a00440d641d78a2214d4162808b0042094c1eb81d707620b1c1a78057055a2cb415f87790df5075e0108b2d04ee21f444387dd0f8a075c2478cd2858b1eac04542a9971608cc076425397162cbc2c180ec8117548c1628011042209dc43d88e11cb2022c129840b004209dc44387c510fa44d429a85a31a4235b41e083950df600245d3848f0e1a0cd437582a919a5094e045819b0589022e0088021058a084413b887b11c2396443e87dd0a6a022c17582531a010bae5988d2323723592129d1351a422cbc137845304a62e9c6698c5f0dd60502045c0110042084413b887b11c239646808021002208446b6802104ee21f43ee8b2f01163afc1d3866b19a50b1601082c50b0235b2162c0210a2203b45c542b19cb204a425542a9875e05b41eb82c71e0a05049d8937705f20a241798263056a0ae460e42938a6a137c13b887d10c213ec43f87d710f6219c890870d0e2a484c2f2811f10860c3c763815c84a738b4020887d0fba118a0edc76b07964484410870f0e2a076a0f5c2630055075e1b28b1a83830d3c27f4189852606220a0c3ad02de0f5c1a782c727624ddc17c933f26760bcc0488140818f1fb44748796804315fc00881c107c207ac01081c104a6075c0ba879d05523d9c0638294855307040eb809a852b0ae4639425f8d7e154a0f5c82d10b209dc0d641d7838215fc00881d7105a216413b825e83af00840e0825303ae1e740c58295056a07aa14ad1a702ea031c15a828519460fc463e40af816a02bc144864e850b1dc439283e707d61a8c2518fea84ef168427a425f87c206b20f5cb9d234e32b2056c16f042e0d3c0569234838300842bf801109a207ac0e081ad0b4214d42e1887b10ce094c0d390951ece0a12129c1c12a5907ae010879d0042075c0e085bf05c6168429a857f09a2170c43d886710fe1f5c0f580112a5a097c14a82770766469c44683df081604a401e8beb03960d6c154831b275e079ca1e85ed04a605fc3ae867909b63ffa154d4b920d20c2483642959fd60a163868277881604a48a28d2a84bf097c17141eba34e0b8c3b887251fd654b412f86a307ce07aa12fcd3b1986088469541d78b7e06a40e0c7a50041046e5e080e1194902b60e58771075a3d0412f83d9058e05bc99f81d903ae07041448feb052a1ff201fc72f0236523c15c8c4680430084056803f04470ae463a403f804200441f081ad09a2385c44387c5057600fc0ba80ad044606d413b827d018e0ecc12e816d07b6424c60a8d8f0cce072c3b7912d25be1ab40ef805e84fb0f84999427789a2385c44387c519c61b2c2054223804200441f081ad09a20aec2bf827d015a088c5cf94c11829088e01080ad036b0ad4657417b8a6a002208dc391071e30e2070c2c7069a072c17b94091d6d015e16383d702de015c12f83ad267e11fa056c02107c215fc00884d1035a549c38c803f0816004401080ad007e046c1d7862b110e1f1415d83e1035a15fc26895270e1a0ae413e82c7056a05ec3b7859b069e1c14aad938b01c2048c5aa417b858e0ebc0b6857f2a4e1c3413e85a3069e05ec1eb8f05236204b409981b5184105ee2bd82ea823715fc26883e1035a549c38c840b075e05b41f081ad0afe134413e82c702361dbc2cd90a1069e1ac4382955b288205ec17c83d707c9046e1f081ad0afe134413e853505760ad4163816d2a4e1c341a7807926762d9c1639441075e05b41eb8f05267e46c4096813300ce10e4311811b00c207ec5e041b5824626ac11682f927624ddc0da82f2843f1c14070955a84270e0c1ba82fa83b70b142b44195839622f20bdc17b0d622d420bdc2b116cd050623d8f04823738b443e91350df61c341e085a3075a0e545d3878100121bac34a83352762101c142811b06fa107403b9212815b008431582b9110e1f142478c35004218ac44387c5091e15fc268801107c206b4a938719197618ac44387c5091e15fc268955f0d7e02b4a6882bb179d02b6362862a80bb53445e84021804234f40088021035a01740a080ad0c5621ec4708e59007e33bc38285d707621dbc99980e19e820d3c345918d246902b60a0805d0afe004401081ad01da14d469b84d10c56158c43d887d02de238489a8e59043e0b1c1eb952d069e) (ReplayFast.packedGroup 6 0xb4718428f90fa1f7443d88e10b064f7c6cf8c451cb231da142d0f90a1e41ca0e0d461188105e60fb867104a900b601683a507b6066c18d938907060f8a02ac357074a015406a80cf07b605bc12b8255052e0744161413d846e3d72075d235054501ce131927080d70f6c24592bb03be44e41b640358be617bc39d403190aa3e7a008c0110a6a00c41d28503005e008c05783590f5603ac1e481271c3a01cc898854d10f6155c2e4870d099605e41e782c7038200d4035871b28ee01dc59a830d027a0a3ca8982e1098505e6039857d0b021eac3d28d810256341a075c031004600bc00882850f4a0b1c1e780af0f560d641d2850302f209dc5ce887d0f0603ac566828f858e0d6499d83cf074a05b439a933f0122125a075cb91173e09dc43e913512962d6c0759580850b00c40118011043b1e9410e425b8ee216e4979421d96ea022c5cf41e78cf2095a0e0c103079216842818073024e15342118557066a1c349099573236100862418020802317ac0e08031005e1eac3d28011036e14ac1e485a525d20c643f6819189961554399401180221e941e495250afa06442d292e9226221ec2e484d31a9106462d284b30922032435f81910fda23a49e38d7e838300bc01181c083b7168c5ad93ef1599070600683f8836f16042be8d7c82f316042be8b9281e7160c2be8b32805f31f401180310f4a2d9c01781db0b02564c2d285810b8a21ec8988caf079a384c98e870d023e00d4642402f8b4a1eac1ac8cb101e644c415e8c87079e00ba08dc4d50a9103ce43d80f2815b16041804031a666008e0188c7d015a00c40e0819b0f560d641d28179001a0b8c0db887d10fe21843eb81e70b0614bc29a8cb10116321c011811a83cf14d45828b030116160457e802315aa038457f417982f2076e29d8ca282f32c042c181790b8a168c657417990fa1f749f88c2502f2308a0e0c7a5015906de58084cd195102b601880ad192105e61878c1e80671b9c1694031806202b401987a5198500f658693ef186d00ce01880ad198600cc0cd87ab05c614d46718b0b007a3382019c031006505de12a806f043100ce1578c34806300cc3d2803082630abc6314031806602b42df81ab0b7a0f7c2df81a7001a0a1405792bb01761cd4087803703ce0874a1e803101e315247f3403d8796160c70993a30e1e1c54360803c819b0c1c83c4033806602b406687ab019a2c7c17580ae81d70f2c29a858127461b04890870f0dd61bcc9d881030525033636f819b019a003428c40cd81e2084429a83cb0b4602bc2df80cd10f623843c980eb06121c3435f8035051e16eca3240f183362d02066c5770b8902963ee80a51b02393463b40a588ea35fa019c03300ad00f62d185830b8a21f43ee93ef250a00f2049c5690bd2138440d9348807b168c2c185c510fa44d49d1876b02ca0e84020877f090e1a12019c0ad014a024c066803d01e20b8c01940f1814a03346fe887d0fba4fc405280cd1bfa21f43ee876f0b7605bc6bf8c75036e0fda01ec2110b0637f443e87dd226a21fc3eb81791a7a31d46c783a11b3e36bc3bf87810146040c37586950e363c54689803d182903362df853503b60332049c4790b76120c2c1816502de1dac2d183cb01e204c43bb876f0b2e076c2bc93a32242171426e86c110fa4d243ee886103821c3c12d810702ee4f6427d80930c3e1a7c23b425b85ce318a0e0c2e318d504c62d1858302ea084429a91210b8a1c6443e87dd0efa0e9443087dd0262398c0e08d04826335f46398d11020e04c40a040f18b4603c49f781db8b7e1eac01b40a58b7605bc23c81db0ede165c2bc84dd05fa0034241858302ca1dac2d183cb04b6318c29d93a3224217149a486c10d8621f44d787dd10c2041c0bb84fd09f6029436d861f0c91076e0ed82fd801a00ca0edc00d0b46076c12d847518c5096e2d193ef0b464fb4265852b0796168c22793f083b7003463983cb27e21f6c3ee88e110fa0bf20bcc5a10a6a4fba078c21106a214d41e5876b04b60e742c181651bfa4e8c890804110f621f444386c10e321a6c40c87dd090e076c078817886a308442d08d7727dd0c3e2d1847486130fa472c8b3a860315f465242eb897a069a056c0ad05d606cc1f080af05ce069a17ec2f30b461e5405e86bf092235220d9c2b5195903ce05e8ca4815b0bf42c087770b7e02bc15a8c7d069e0ee407980cd0b7a1c9405683eb0d46168413b853503663084096807710fa4fbc43091351602085c5d383af0b32193405886950dd6328c18093b081e702bc24185810eee16fc1a782c70772033413b853510fa1f744309135042e2e9c15d86950dd618640a080f3078230945e18f27239a2c141d792bb0b32101c16d8ca7276202c4180c47d09be040ca0c84b081e71604ab582b91c264e8c4c787150e1e19fc07942fd8a9e0f840bd82fb85c6069a0bdc5a107760e542c0833f02f50bce29f845a85d70ad463e42c58e8a3faa15fcfd52a6210d47e542ad80a6105a154c0f524110a6e8dd83fa853314c414d42718706017e165805e84c31e14a3941cf8cea073c12b41b387b246c490984a30f3506c60d881b31031086e1ea81f306aa0244a6a40c7818e3cf20c0c1cb2296086c180818084a7529c3ed4233a4ce4e9a10fd54f09ee0e2a0ebc0db0b9906561d68194815f015c3ce80211ada)) (q (ReplayFast.packedGroup 6 0x31a424780f0814b06dc2d180a5017a0ad469540a5836e004401188870f8a123c01b80571a56016c0528d3a836f004401181b700b600dc0dc82e3055e319a0dcc037002206e401181b700b606ec59b41b98022066c0db80110046016c01b82b51a5d06de01b8d8f0f5616fc0db81aa81bf042406f41b7806e363c01b8057014b12f41c04085959e06ec5cc402f9742016c5ca4011805e2e440428b9d002211ca042c02f010a00dc5cf81b7159a029428b81da814b0b8c81186eb05ce02920dbc085005e2d9c25e83f8810b0744017c085005e16fc651805b0a1a32b2098c02f1926016c646410b8b7e1432042c0af010a15f40db80f3097a04c2042c0850632132ca92852b098e1fb4474913110f60f242d28535017a0d9c6ba4085806e0214a928733006f00dc418810b004505ee36a83dd271d042e92080ae81e32c8402d8b1c806f00dc0dc40df8afa0c8c26f852d094100de01b8831015e49043d281a6806f0b8c078813d0b0216844188037015e1cd4081853502f6070413b840b194621fc06f87d70cbe301a078c8310f3a00346bb82d50b7e03c40574037806e00343d29397034d00de3d288310b7e00dc16a80af2482069c078c59902da096c39a80bb001e03e43349281235e01147f592a509aa12ec07840a58a062e44052810b16dd07460108b8a83830d0c1de827481d70d0c07540bf8e3202fa0ccc383046506462d382b082fb17cc10d41798da6126207fc16f0bfd004616a8010806703fc01941778ca6045a075c5a301d504f6378832281d70f0400440d5962e3a9c58940cfa0fa444c2839104817f198c72c40a5972214b45cb401781e61712005d2cf0cb25152002c0170b7e06a400282d500160042051c535098901aea418162800b02bc00b9333000a0294051801700d617ac29a8127019e1604076822f04ee564c1b0887b10fa102c43391350f4a1dfc6bf86eb017d033e0db80ed0f4a363a05fcddb094e1c6a035c0a5000a16940ba80a305aa00443d28095036e0fa41e28125057a564c20f87ed0a560642002c5bf002e06a405292bb0146005c16a8011173a2d6c2c08005172e09dc43d886700d60872002c39f0b02005c4a5848305aa004414587a5012a2e7c28b8b9116ea168c1d18041078e21f434c93a31c2644d43228315000a0dda035c5a107a20d641d7816d058e26ac5c8822d0e3601ac203849704c600ac386940b2775029600b932c81471eac2df8017035101ce03984b2810b15f46bf40738b6611e43b3406b858e176400182f880bf553c10f84f709da1a0a00bc017015d01562199106808f3f7c7cf850f1f9900b615c8bae802f0b5400885bf002e00b43d283eb0356064c95d833c805b00b40cd85850e0a1ec2016c34f058e05bc1ed81ab074a26ac11687910e35005e16a801124820b5400885bf005a066c2cc92bb0f621c14aad82e70d56017c2df802d03361ec42cc955b0d56011c17387052576005c281854905aa00441ed827100d60d6c203875b02fe0154a1e8e3080d70b540088271075e16fc2818549011e078c17f817f00ab14d47f3402d808e16fc00b81ab0f562cd42df81ab05aa004400585030a6a01ac13b80a310fa015437580db06b20e942df854905aa00441ed802d1fce01cc3b28085011249fc05f82e8810b07449d4407382fa0924075402d86b20b54016801080bf033c06a82db05b20d6c0f1404785aa004406d804680ab1684052404785aa00441ed85bf008e066c2cc92bb22721ec4aad82e70d5601543b0835b0ebe500c718849f204d015638283af05b601540fa8083295901560f18261246a017a023c0170a6a0b5400883db02de16fc0d5800b074a0d643d5806b014601cc02a873d0e8e011c7f3808501060b5c01589ab0e5a0be455280f50476066415384b726a902fe1c1872c80ab0b5400880170b7e06ac00587ab00d6028c0398b3504ee21f41ac85a107b605bc02a8679017e1d9437580a5814a022c09e40a5a26a2cd46c780a52b022bea09ecb3504ee21f443087dd07d24fc40e040bf8f560d641d2800b0ea602fc22f80850106116416b84ad135651e205fc67906b20e94a56817905da3cac0fa800303a20b5c01582d1038901ae59a8277051e0fa40458b4080ab06ac023c3590525005e16a801101b6015402387450e8e1cf416a80110bd601ac2df81ab0f560d641d282e307b64d0c09a812f002e02fca0e82ec817f0b5400883db03a608dc249404785aa004406d85bf05aa00442f5806b03561eac1ac83a51b8a0b8c1ed9343026a04bc0238017017e1d94337867505c102fe3d583590ea204f410c81f70712027200bd48b03d602fc1c18265027a080c04e80171ede0aa417b4017802e4f72023c5eb05aa00441ed9343025e04d42df806b03560d641d287530eba02fc0bb81f705fa022402393a885fb17ac16a801107b616fc03581ab06b2371479582e180c208de11b8388817f522c0f5838326ed01562df82d5002217ac03581ab06b20e941ed816f0a8a02fc33c82e1019e035402a808503be0b5c91489ab0e7a50a424942e1896617aa05fc5eb0a8a16fc16a801100d606ac1ac83a50b6e0b8c1ed82e10e7a1d1405f80db07b64d0c09a812f03d6103c23542e181b615149148dc507b64d0c09a948b03d60e0c132840f0b3a19b423541eb83d6522a14bd0790a1e43f2149c503005b) (q (ReplayFast.packedGroup 6 0x1459240bd800a304205cc005195502de0028d6a8163001459e40af800a35ea053c0051a1902960028d54814700146c6409f800a354a04bc0051aad024e0028cc8812300143d78cdc81171ea46704085800a01cc67183cd19ba022c66d8e1d0fda23a43d487af1cce3384661870d0109022e002807319c616ac66e85df0bba068466187a919c20e5415a827318fa32ec39580851c7a4c74064811f06d620fc35f8409179d02160398ce3072a09cc65d82b518fa44c43f6882711d21a4c15d93c7066a097c5e74073800a1e8c66e40158b560052035c5ab077e0cfc092827323aa0d8c57a40679cfe3d2c2838f2480bb0064a68805b059e0ecc02e40658a621f5200cc01907aa0ecc12e816d0c4653440f983550e8208a200cc2cf003201761d380db03450066a6882cf03e6097404b8019298e487ca5a81d5039a233c312825080b70974a71915480af1894467404f8ee61dd4030404186e24bc201fc005164a52fc6a3403da8964c7201bc005175900be0028c4c8047027c07380ef1f05008600291531a2d005e1d98067087209fa008c005247500362d785788013029c002c0050012003401085a3002e11d466b4009802e0024585400d802e003401f8021001200bc99685a3002e004406d85bb00460b8c01e9505006e015c23c85830b46171443e87dd002e520426086bf09964e8c0a2836105ca32da01ed3ef1861008e01b80570b46005c00480110b7e140c04580230f5600f2011c0db02de0fd414680ff004632f201fc017001200fc58640218042005e01f8017008202bc02785350422160c2d1801118d21f7443e85c70996051c0f292930a2d013e00b853b00122cca020c03f002e010402d94bf009d016e01b952e8083002401b953a804709741d381530402096444d80650349005e01185a300ba002401f8b350046168c2e2887d226a005c06a8b3300122cd42d185c510f6238472c804105c60f1c70982c110fe1f5c43e880b09522be4084833b072e197c035857305be2b9c03d8b29037a0d740f34041801203c2011c017007e02bc0048011006e016c0dd821100ba31a42d287dd10fa1724269855f252606ba00bc009007e2cd400b85a30b8a21f43ee8c6900122ccc01f80230422002459a80170082168c2e2887f0fae21f489a801109522c84084865f15ce4f3401285d28047002401f8b35002e01040118b3280cb05bc1ea825d074e45b41c680b901660b340ef81390055008e2818009166a168c2e2887f0fae21ec43388e12262004425484df1642101408480850cbe008c0fe9393287d005e01f805b002206ec108805d0b4a541400b405b801200dc59b805b168501762c187c90b8901061c780ea807f1eac017c0092a59008e0048ae1027a2b9a006c53b19ad002601f8009000a0ae4011800d1869008e01185a3007e0f04017887b11c21e5435f82b9057621f489a8009000a17ac0458c350012001401b805700220ecc12e84b9017601049c882168083017465e403f807e066c0028009198500fe01f8009000a0084020800500122dba020c5a30b02002400280ed0bd6335c05e845510f500fe004800502163382017c009000a02f466b402380120014010c03719c5005e01b802e8013008400b838f068600dc02b80110012168c24794cf105a1afc42c80bd00462e4406d9480804700242d18017091e20b442c80bd078200841a1803700ae00442f5853509de09d46828d7d0b7e01945c84009801200dc027805b1b1d00260048021007e004401b8057000a008a01fc037173d008ea8280ac8013005c1c78343006e17ac05185a1009e15f402d8109017a037c004887d10fe221c375836910161f5c3e282df02be058c08f8227182a363c01b8057002212e42eb80230d4a1aac048883e8047001401b803e8043005c0c5827c802f005c010819b0a2e010401180210a6a00dc02b85eb03ca102ca1884908083005c010853505c601cc0118011279a016c63182b7180d0086039839b00b6160400b80230b461714020887d226a1dfc37a86ef014a066c5c885a30b8a21ec47091310ed600840b383cd1c7a4c749e38e670362032c09086450cfe024a052c017004601cc2c085a30b8a21ec898840500b6066c5c84073802e01cc3d5852280e7005c0cd8073002e1eac5ce4073802e008c05285eb0b4600dc02b8599002211e422a887b017a0bcc2e484cb1afa35243b7834b00e5029600884ef01da1014093857d0fd634143eb93cd0d72301a00bc01700b634aa00bc017014a17ac69d8005006e015c0089333015b16dc1ed83b70ede16640b68479042a38c40bc85b50af202dc09a80c30dc202c427193670c5a0712052c017004613bc205401780224ccc00b9333006e16fc3d885350a06004401b80570b7e019606d8e31227204cc0968289016201947f3811b0099008e011805b009f00dc6bf4023804600dc3d58d8e804700dc69e4017aa0a17aa008c04f0b46029400b8011004602b443e87dd18d22c02056c017017a328a052c01103360bec008819b009e168c00b80230a6a02940568131078209a2052c011006e015c0cd82ea809f005c01b8cae802f0044052819b036e008c0d580f30b46005c29a852b017a0f2c2e3804f1aea132c2278c6883570044052819b004621f43ee8c691666016c3d58b3e814b16fc05281aa81e321f444387dd0f8a) (ReplayFast.packedGroup 6 0x42053d087015e11b4053831d03d2047c19a80b1210e02bc23680a7063a07a408f83350ab633e405f8d5a816303cc08d80bf012d02be18e823f2615029e843831d084a015411f8330814709740bd40998db619fc38b86268073072c09c4037823e04dc14c8210805f00dc017401180720f840428099002203040534039817a02e404c80d5071e004405383bb0052209c40780af01d609cc01c9249014502be00880a7013202c43ce80ae8163004405380b1013102f615a80d48163030409040af814613bc00e80f0813300240124011802206a404c87a5014600240128121002203ac05790850fd244d40af40af81321e940518121002203ac0048025015e02e4a4d88d302bd02661f087770109004600887a500221e7406a80090246009202fc147002302c40cd80d50022066c02f80af0012028c0cd80d5004a0e3c1a183c10052209c470882b0fae169ca6793b90d7e1c3409481f3013202f2094c3d7065e0cac0c9861a815f0fb406a8355057602f204cc099015d048e09083f1015d03062f380ae80ab048c094805502663f32056c04f0389027e2c884790019026608485310cbd017e00e81ac8087010c83b90cf029a3f32021c04320d6053c7db404382a205647cd4021876653aa00ec0b1033600743d8939702c500760a980b1001216dc0b7876f076e00740b283db1c62541409786f7015a0c2c010854529fe0b4c1c689ab013219b4060804308d50086058800902ca5414056830b1c6204d40a9801d09b64b2c010875d016e027a010c16501620024a8280ad09b6036c2db92c502ca38c409a81530162007496580092a0a02b418586f703361d1402f802082cb02c40cd8163802203520a9c0b1033616dc0a9804500a6058c0b2846b29fe19cc33687510e8a492c0bc87b104f60b120bcc5b702f1059604f816302a6014c022805f02c6054c02980450e8a1d443af80b1033616dca7f8525026e059433786750b9601843d88179832617d42eb416580fe04c47db8fbb08523ed20b1c54502a6058c04f8e2100a2014c02280090162066c3ae872106be04c43ab416381b6054c02880450162066c3b0875d04ae04b20a9c0090b6e48cc06485208163002401281530162525c3f288df02bf3a9c05740ab815202ac57b4153899204820a3ce3101b6425419382aa828b0d34340413d82ca0cec16082531d7d04e61d682cb0e020be2099c12908623f62094c12300aa111c2178fce80ab112c224805482470afca98844d086e43fa08bc62121a502de05b873f0ada0a82082c105068e0d04674410597ca0cfc5eb40b78e7e02dc21f84271f9d02de7e3843321c5025604a8d210f5e02da04ac561016e0064597917b020a35bc04a8d6703ba04ac0128d01021a0aec5ff40959ac6045c6b68395016e0064597819d171604146b785fd056a09cc04a4019816e00643d48d6c8033006401294bf1ac500660ba83e10346048c3ee882900320ee408e8d00824746e46b140199ace04146b781171ada114c01282bb05722ffc62f835b056a4d4c0c08ca111ca006472c8d00822f1ea405b41058f4602da04ac0251942025468040e1875a0382065c3c111d503262728118810b021406a87ab024102163d787a91a75019684486fe80c731ac031808516b6032c0648129189e01940ce8af70f4631d42d382bb175e318c8dc87db11c24ee43868123034d0196064819d0252313c0128343071e009457b810518c6045c298806520aa01f41aa8bae8253067c06440cb810a2d6c0648133019202145ad80cb033e313a065c0cb0fba20a4089c11d1885032e06480cb0f5231ca065c4571b5d0216635808515ee032c62795750fd21f748dc8c6281971ebc0644085819202140d08c4e810b31ac2d480c9077e38743f688e90f46077415d8c75010a2ebc0958793056a102c38681231841018e63580c90a56151c62c8c6302522d6c0898af7019204e462783bf07fa04f40818109010a018c065870d0e32102c163834f0592048c15a8c20827b16a409384df02262bdc09c8c4f2aea1fac3e085130fae1fa443080c902ba10b427d87a90b0e31ca09cc1a10191044e06487a918e6044c1df83cd189e1e9c63a4129819231ac0948133833a2bda094c0c918c6151c62c852b020e04cc01287a918e636bc3ed87df11c21f5c09c833500fe057408f8129033e310c62787a31e0a178463a4139820e15ca099c0c918c6041c2a38c59292a067c3ef8c4f0fae0d0c2b940cb8f4631d2052c0330af100562a084d90029024683d90d702924172018c091006205640ab8f8881233e5c8378155207902365f68bc717ce52fc56d408b824e04a45ba403f814a00fc0494073847e1172012c0cb0116009466d809116de032c66b807319c6169c0cf819d011a330c5858cbb23720f043ed81f1057223841a38c350f2a0ad45e786bf29a231f2046c02519b604a4298809116de032c0cf819d19862c2c04683f2804b032c3d180cb01222dbc012819d16150096671809116de032c0cf8cc3078204cc65d8cd703e20d1c5e782b5004a31f2099c33f03e2335a089c5a9024e0782048c091010a044a002c0051a1d04c60028bda825b00144e44121800a362a08dc00519ed042e0028b8e81e700146a640f1800a360a076c005170903ae0028b9a81bf001468b40d5800a34e2065c00519b903260028c6c8187)))) (q (q (ReplayFast.packedGroup 6 0xed400f80b1825e1e1a00fc01f01fd028e01680d502de002403c805f033a060408a8ae5004a16241a194bf18261e7c2308c1480bf035402f8008803f1ab40eb4009803e002426c80de805f00bc0738081819e0a5c284850520e900be040802f0a12143c819402f9b36404a00fc01f005a028c06a401f81aa00bc06a80090b5e151c016825d060a007c35f86cd016253fc336846d0ed250449cc90168163008c0d68189057602c4677401f80120354016825d060a130c06980d9003e4e6405c81ad0186060205cc5470b5e02e499740c38312137c15d8cef1a7a14c40c8401f805a004c8ca81a3016a00841d9801f02ed02e638f846d0cda1b3489440b1818e34f2040d0352072141c80c406582fe00c2026c205013e030c30a4009811e013405c807f00ca00240588fb921863ed409a8fb680130394004835f024602e403f804d01020aec0c0826f15be03c43ea40819a3a2f946918b1b07420202072c06503021d84074400986be037c0478065001202e403f83af033a0bc407782bb020a36fc7e180e51f3a042c01f8187024a2e42085cb4b024a2f5a082c0b900f503be04780b900ca002406f835f033a0ebc178807f01de36d47e180e502d63e64674812516f503be04780b900ca002406f835f033a01fc3bd807b1b7e03947ce812516f600fc08540e58b2a2bc4a1385af045616d203dc16b012901960c080e5017201fc047802d00ca02542ed807a81cb136c05cc0b901bf04b4017c02f04ba0c140d4404d8262013405cc02d01aa097418284d70666068a026c0df00fe0414026803d066a023ca9f80b881bf04140b5807f009a00f40988335011e54fc06f8be7007e176c7e140df809a0d0467740b980f6061c1a08be680f703c40c5404d85760cfc5ee403d823600f45e9833b178d008e5bf82bb16a1002603d804d01aa00b412e83050012068c0bf80df01ca0d7c011814902ae02e45da8543027d0396026802d00f6035412e8305034605fc0c1800901ca0dec07780b9027e150c39683fa81df0354016804d00f6097418281a302fe037c004814b0bba2ed2072c25d060a002403d826d017201346f981a302fe037c0a4814b00462ed40c285470ec620f404c40098012063a05cc0b91f3901ee03d80e501de01340cd8bb502aa053c0cc419b8bba00420ccd00b250e40520c7c13106be008a0c5c03f1f89062660a8bdd02562d4206ac75901a900b601682bb056e313a016c02d17d5061e5ec82bb19d5060669582bb180d05f6677812516fd045e3098117219e143c86d41178a0e045a023c159008d020607880810fa9042e5a6810b05762df2085c7af021505ee14290e081ab03545f54179884a198200bc443002d05ce220801682d7133c00b4165887e005a0b1c43d002d057e224801682b314dc00b4153886e005a0a8c435002d05362198016828f10c400b4145885e005a09dc42d002d04e62158016826f10a400b4135884e005a099c447002d01968618064825f0dcc0cc41298c0205f2091c7a900110486027860e823b013c0e3411b868e0d0c19f8bc4823318a415640fd8876005a079cd2b004a34eca5f8b1e81e314f400b40ed80aa02642a0841281d71d2c58f4045808a151c04ec5df00a9011607a8885094a03d402283550139011607a8045013b0674a2c4045808a1cac0ce8e98808b067407a8045023201bc91c85470eca129407a804500560ebc17a832d049e05cc0fd832104ce0272074c017011e133c29e867c80ff01fc00b40c389ce08a2018c031018502e60738f80816302c47bc4031817200c206fcf9101ce3dfa06ac2bb05663242061c0310b9e052c0a78f8e8183195404c40bf8a1611bc00b40bd96fe049c69940b9829205440a68f92816f084c16140b181de03a47fb40818102005a02ac46d00aa005a04cc469016e005a01fc401002d007e1d78188802f005c68c87af003e00243d5803e803f006400b8d1880330684008401780221e8c6ad82b918b2025c6ac801100322c9c00b80bb003e4aec19c40178132005c05c801700322c9c1ca80b119f209cc04982bb169102c61f08019164e005c0b6800121422f8a00bc019164e05b40008011003e072c0588cf9033a4284163834d028a510475b810f0dd602f49ce88d3056a005c5b181f90c0902f62c3858b1a8102c600c8b27072a09cc0498b86803f02640124019816233e400f858f10521f7400c8829030e004205cc2bb179102c604c802505762fdc053c34d06f1026604b8d5907e2352204bc7a90021024e0ce801080d70cfc1e0839508a207c40b5823501960264a674019aaaa02a400c403d868a0d04659401da022039c8364005817a421c23680bd210e0154002400b8b5602c2002c0a7000a16dc3a492c6800b01ac18e80770016082c00e80a703d2047c002870d01262dcc01e8cfc81270cd418b881510261fb44158093078a4c740c7854b0c8e33341ab91eb1a35024e1f6811d16f101ae18e8077003a029c0f4806b0e920012035c31d03d2047c0358093033a2c9a049c009017101ae0cd806a8017029c32d800a80d7067c0614005823e0cd409d80fd0a3e167c2d680ed012e046c00291d50fd6204c18982c101260d6403580de817b0c7403b823f214e029c412932e803b0fb4053801d0f4606a200ec7a3003902e608d80df0386024a058c395053d029e05380af8f46) (q (ReplayFast.packedGroup 6 0x42023c2f10021010e30a8010806b1904008403386de0042013c541002100860cf8010803b135c008401b8f5e0042009c5d10021003e2ca8010801b16440084003802216540b6819d04ba0ecc00c801d001a000c00794890036564439a80210872009c1ea862304020b34056838d0ae24aa408090990066004c44d40338022151c00040278022082c1af813f0bde01942ed841b0181006e008800d003206741d9825d257209fc02880ee802718943168764801f003c008801d00e201dc00c800d03fe0d7c1d9819d2b22177402140038022003400e8019076606742ca80032b221cd4010845d002607fc03b835f0a86010a009c011087201d4272820b017217bc32a85db01d9000e00183b304ba05da001c00d003a0ecc0b680130036139407b80f5004e082c0468003041222f2013c0110b5a196c294400d802200740fb81f30b2a05b400680270066011c39d80350c0216bc090404780220ecc2ca816d0ee216c405283aa806700440ce801d03e6009c09f800d03ee07d400c803308721e8c95c888280874ae40184033802215d42b7801d0f520ecc12e88bd22aa037411e823b0d121acc019849d022a02fa013c011001a00740fb87a903ea199c1d9825d0a861c7c0218027008e015c8aa80dd04b24bea02bc011003a00342a181f700861c7c1d980910022150c72087450189009e0fb804f1136009c31782910189011e00885ad076616540b685790b6a032421c9590808707d433383b3048608ec04488bd1e023904066400d802200342a185ad003a07d433384890056139428f403d89b20042006c011003a07d4333803d001a151c04481cf0832011c3ae80988067015c39a400d807a00cc00e8019001a010c02cc5df00210036008803d006600740fb87a9076616540b6824304761d9445e8f010c5a02ec359804f0d120032021c011033a07cc09f81f7076609740b681cf009e027c018805922d6010a02cc1c906fe180a01ec01d0cce0ecc12e80730472090445e8f01017600f472080c4807b00440948058806700440ce801d03e604fc0fa8667076609740b6856f0ae200cc1c6829d014203e4ac88735016a00f40398241020901662ed8098807b00440cd803104860bbc044401d803a097402c803d00b6021c12a8675054e0a8c3a8874506f61b8c114405b802200f402c819b003a01741d9825d033a016c088952101f205da02dc0110b5a00c4a1385df09ca031a01ec01100b2066c00e805d0032067409f81ad00b6022c01e405b80fe52b4004403d9f2e3e7c01e94ad02b10166008819b003a01642ef805b0ebe02fa02dc0110e6a0ecc05a959080b3004400c805d06be066c00e83b304ba067402c92b904fe091c02a405980221364008801900ba0d7c0cd801d076609740ce92b904fe455445a82470189015e008825d00ae02ec8c940578022151c1d9812900a602ec143401d80221774008809700ba00641d9819d003a0cd401e866701064c4404482a700de190402d80572572017a02bc05900ae3c0202fc01100ba05d42ef805e8107006402e801d007a199c19a8489010619e4015824f019a034c39a889e81a70044001816d01f2027c44f40cd85de004200ec01100ba0ecc0ce80870cce0074a2c806f01ea0224ac8873509b2037c05ace41113e3c0200ec01d2a42004400e80870cce139410285df202d02462fb818c803b00440ce805d027e00640d6825d0122021c333809707660074122824b117a3c0405d80b5119e00d431780cd2a1e4c42066c0110bbe00ba05ac011054e4c4426c8e4108c902461ee94ae803b004404386670032017400e931109b206b40ce813f022e05b401a8679049e1194001804d01a5007600881ad033a04fc08b85af0b2a05b484f82a7006a1b343698121096a022c00e408780ba0064004405f80f602441f48025019a0cec0a890cc808f176c00840438a4a010c0d68159008e04ec0bd405d80221ea41d980b50e6a017412e83d500be528402b82a480bf00442ca80b50e6a017401080e500be021a072c0b50e6a046c02e934d00220ecc12e819d2b221cd40728280825300442a381c882370044082c0990bb60312072c05d07aa097418f82a50546039446784bb0c5e026205ac25d0766041405a9506818b0314008410587aa0ecc0b68105076605b404683d5070e48cc19b4115802216540b6849b03dd042e8c98010820b02349198387065103fe00885dd013903be12e93a122a9027604e801081d301bc12640e783da08c411240e5a40601b413f40df8cf2119206cc15f028a03f47e040d3806a0832003c00700b9033e2c89314802f005c8748fc302a6437a00bc0cf002e04ec87e40cf9f9604dc7e940c78a3e1d1402a40c58bbe02fa061c54708cd02e62d69037060502c67e9848d1fb5028e0868024811b09741ea90a10189001e1aa82cf025207cc00394b7064a19bc12c405f87aa097417440378b5a44c413c8e3c803f00b404682bb00be067458f808d0576017c06a8037003e34ec2c980ff076a02c200fc037011a0aec06a8009003e34ea01bc0d5030205bc0048e630fca237c01b80c7214100de0c083a10eee023406a8009004a0d1401b8e30811b017c0c080d50012028c016819d15b602e45f68e630fca237c06180cf075a0232067c25d07ae05bc1c680c7a73e226a061c2c7297e2f1a05cc59301fe) (ReplayFast.packedGroup 6 0x38c406d819b012600840b780110cf2001c8be82a30d9a1b4c0f48005008a006400e80251c62047c011801b08a6070c588401b8ed62c6c674858f0035008e3b58e31023e162c0118cef078e01cc2f38b1c8047114c0e183e8803b025c718811f012a009400e801703862c5a00ec76b164233c42c6801b878e01ca00cd3070239005e054858d078255e419f8d108023008400f400d820e34aa005c8e100a9002600180510003000c01081a70006004402c80010336024c004800b00ca003404e8119002d003696c82070082514a005c16f00b90026017819b001201ec0058031032600d2005c03501ae0132004c07f00b200bc0cd8021003200243a2805f001a002c20a4019833600bc02c8019011e01fc03791df25960734006810b00ca0a0a008c0af007a066c0018011003602240c980d701a21c9c041802a8023000c0498021003a2c7c0d680971a7a012c69d8011012a229c3ed87e511c2237c72c909d19de1bac0a080f2802334ec008803317d623840798e59014e33ba00ec003004206b404b801d003e0ad40da81b31396169c229806b004a029c642401d8006024c01080ea8037492c0c98088803301fc03b40158d2a003c01240139682344c1dd8444801f3c8c0ec811c801b014c0248076801701c404e4009810214940d6400380320f840d18019004602bc0068009001e000c0238059012e17c400580150445002e03f809502d6066c005809f01e200fc0c1803b0161003e00480af0046025c0d98095077e0e542c5809b036a006c139882711a6102c01483490efe0d54982802480131d6401683e100b60022006c0af0032008c0088097001a305460985ab072a0ad42088bbf0816016c016400d80320074057816d001e008c0cd83e1001a19e400981ad008e049c0ee826b0176000c0128087006a544c01c80430eda13a431d805700ce378404583848027004c33c819b002a124401394ff081a08a40da400d803a0efc0cd83e101420ccc023800d004a00a44138037009d011e15c806280470f840d182b916b60f840118003095d006e1f0819b006d006600d81a30032011c03081a70032018404b8d3b189e02bc69e8b7f00fa102c03a812b035a00340368d2a80fb006404b8d3b00fa00445f5407d803202bc69e8b7f021a07cc1aa80250c0a234c36c407596fe02bc69e85ab079a102c0be93eb0fd21fac3f691350fae23a4733870d00fa2fac046807f0cf234ac2c38ea72b020094375835b00e90236205807d17d651c40ae83351a56161c07895810cf20262030c01916fe02bc69e85ab079a1cd4081806100b60234205817d17d601f603e855c80c3006404b8d3b0e6a040c05d8c91210a1fa4050810b10c200541ff8d2b035a161c030404780322dfc0578d3d03360254023807b012e00dc00a8d3b10be234c0d693c30256313c20580910db20092048c05b012a006404b8d3b0b1634ac07080d480b705b40484047810a025400c8b7f015e34f42d583cd02ce066c0b6803711a64f0c6278047007a00540d680bd1c3a04ac3f4840b1a56066c11084df0a621084012907908e201e4447805a808f0ecc04a8019008e00fc695400380060ecc00c8667032a072c1ad92b905ee4e5416e40a1803a006419981a6806f44c401b84050359027e023803e811b02ec04640998dd601d201fc0f1007d024603c800281071d143b4403f807e01640cd90e8801b004c0918479075e4aec0b6800d01060244272817101f6038c39684f28123004c00e8479040a1302041c479257600340bf810f0216020c102916327a902360ca800280bf066c02f4089807a06fa02fc46500bd00e61ad8038804f009c066402d87c200b2043c01d1c51020e00e931280eb066c3b24073873204f201bc059006d015601e80548017025c05780731a0a02bc6bf82b51946002c1a383430146301a005c0971afa02bc6bf82b5194616ac1ca801b0016032c08f870d107e0602039c125067e35f40058d7e80ab0a6c261402f8ebe066c02c8055011e0d7403981ad00be0124044806f26221d2401740738ebe066c02c805500be0124074808880db04240124015879a0052030c4df0a6213ea02ec09100ad012e1c9804a809f31d415c8d3c809b4c44024808680970e8469d4043801a018412c92e680230074006820f006a010c0088075254a02641f7806d00b900460cd8035041e411400e800d0106010c01a808d041e01543a886290ca219ec02780af00361d7c207804d02d21b5c07393130d1e494c9a680111e9a068c025819701ae01ca04cc035003a0034952806d013102361078035201e010a00bc467002d012e025808d24ad024607c946b2412012c085408da8d6015a045c61711aa467c0bc4087a596042a038c04900e1020e00d8df280ef3ee40a18fd280eb003400e933080e70eb405b406580ca18940098059261e025c359406580b2066c02f86a101fd017e032805e80e34c4401a4017802e036400b80711f8a04d47e64071802e05340b290e080233a4444f80b300210196038813300c901c6038814501fa438a038d0eb026e43fa032c05f02a205cc86f403791c24f1c35f803680bf017c87490e1028e43d202fc05f21fa04e4887405f826a058c8834011819e004202ec0c3002100de01b8010809b01340084045808a004202dd2050021015e04f8010802b005400840518622))) (q (ReplayFast.packedGroup 3 0x24c010816f001e2d041e0801110561f5c009816101e22cca009c347067e0d0c1f48079059e2b5a008c2bb00522b9401282cf02460fa43898b3e801f097405783db01b605bc9bf87dd0fca20a446f801f22fe373436686d30026025c1e08017005200541a4400b8d2a003a003c003001200040498095000e0ae457b937f0fba018c41495050225001e00180930042002404a8c4f163e14cc0424005815e036c0498021000a025404b804f000e34ec6278533163d001e04b8295078202ac04b819b0572162c57b806900c6002c3ed40058126008400280970022001c00f4011815e02540098d3c800b097401e809707b6) (q (ReplayFast.packedGroup 1 0x2c7c00887df0fca1f5c46f800d003e45fc6e686cd0da633bc04b833b1a7600940058e0680231754695400d80fe00340ad400f80fe38c408f80af01b6) (ReplayFast.packedGroup 0 0x180010012001c04a800501260084007825d1c62047c1ed80db02de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36650 : (runProg 6 (evenMask 217) (s36650,get4 s36650 0) p36650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h72 h76 h80 h99 h103 h106 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7010,(R u1 Z3 1)⟩,⟨Z980,Z4467,Z980,Z980⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6080,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3761,Z7390,(R u12 Z161 12)⟩,⟨(R Z1143 u88 88),(R Z4656 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5525 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2687 49),Z6274,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z455,Z4139,(R Z7771 u99 99),Z455⟩,⟨Z1359,(R (R Z5111 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2162,(R (R Z5676 u56 56) u120 120),Z2162,Z2162⟩,⟨(R u124 Z2976 124),Z6542,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4296,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1492 93),Z5266,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z5852 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),Z6732,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7086 u99 99),(R u65 Z28 65)⟩,⟨Z998,Z4514,Z998,Z998⟩,⟨Z1789,(R (R Z5427 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2531 49),(R Z6134 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3810,Z7541,Z244⟩,⟨Z1194,Z4692,Z1194,Z1194⟩,⟨Z1963,(R (R Z5555 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2756 u56 56),Z6377,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4176 u56 56) u120 120),Z7825,(R u12 Z513 12)⟩,⟨Z1400,Z5146,Z1400,Z1400⟩,⟨(R Z2237 u99 99),(R (R Z5721 u56 56) u120 120),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u124 Z3029 124),(R Z6576 u99 99),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4336,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1510 29),Z5312,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z5964,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3294 128),Z6774,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7181,(R u1 Z45 1)⟩,⟨Z1024,Z4548,Z1024,Z1024⟩,⟨Z1832,(R Z5447 u106 106),Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6190,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3852,Z7610,(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),Z4730,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5599,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2802,Z6420,Z2802,Z2802⟩⟩,⟨⟨(R Z562 u76 76),(R Z4228 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1421 12),(R (R Z5189 u56 56) u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2273,(R Z5754 u106 106),Z2273,Z2273⟩,⟨(R u124 Z3081 124),Z6614,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z904,Z4372,Z904,Z904⟩,⟨(R u29 Z1557 29),Z5338,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2456 u64 64),Z6002,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3333,(R Z6839 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,Z7285,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4600,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z5479,Z1863,Z1863⟩,⟨(R (R Z2649 u56 56) u60 60),Z6224,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3880,(R Z7734 u99 99),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1330,(R Z5081 u106 106),Z1330,Z1330⟩,⟨Z2107,(R (R Z5648 u56 56) u120 120),Z2107,Z2107⟩,⟨(R u113 Z2928 113),Z6506,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4260,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1468 29),Z5223,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R Z5797 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6664,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z931,Z4436,Z931,Z931⟩,⟨Z1606,Z5362,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6040,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,Z6876,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3559,Z7039,(R u1 Z11 1)⟩,⟨Z985,(R Z4486 u106 106),Z985,Z985⟩,⟨Z1736,(R Z5401 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6090,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3765,Z7495,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1147 u88 88),(R Z4666 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z5532,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6284,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4144,(R Z7779 u99 99),(R u12 Z475 12)⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2199,(R Z5692 u106 106),Z2199,Z2199⟩,⟨Z2990,Z6550,Z2990,Z2990⟩⟩,⟨⟨Z722,Z4306,Z722,Z722⟩,⟨(R u93 Z1496 93),(R Z5278 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z6748,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7090,(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),(R Z4527 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1820,Z5432,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6146,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3817,Z7559,(R u8 Z262 8)⟩,⟨(R Z1198 u88 88),(R (R Z4696 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,(R (R Z5573 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2770,Z6384,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z522 12),Z4188,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,Z5155,Z1407,Z1407⟩,⟨(R Z2241 u99 99),(R Z5733 u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3034 124),(R Z6584 u99 99),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4348,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),Z5317,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),Z5976,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6800,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,Z7212,(R u65 Z65 65)⟩,⟨Z1031,(R Z4563 u106 106),Z1031,Z1031⟩,⟨Z1836,Z5455,Z1836,Z1836⟩,⟨(R u49 Z2588 49),(R Z6198 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3856,Z7690,Z300⟩,⟨(R u93 Z1286 93),Z5060,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5612,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2827 103),Z6428,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4236,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1435 u60 60),Z5198,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z5770 u56 56) u106 106) u120 120),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6630,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z908,Z4404,Z908,Z908⟩,⟨(R u29 Z1567 29),Z5342,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6010,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3361,Z6846,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7324,(R u1 Z103 1)⟩,⟨Z1091,(R (R Z4605 u56 56) u120 120),Z1091,Z1091⟩,⟨(R Z1867 u99 99),Z5494,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2653 u56 56) u60 60),Z6240,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3885,Z7741,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1342,Z5087,Z1342,Z1342⟩,⟨(R Z2133 u106 106),Z5654,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2942,Z6514,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4268,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),Z5233,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z5805,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6676,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,Z4446,Z936,Z936⟩,⟨(R u80 Z1644 80),Z5368,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2500 49),Z6052,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3462,Z6927,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7057,(R u65 Z20 65)⟩,⟨(R u24 Z990 24),Z4495,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1754,(R (R Z5408 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z6108,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3773,Z7517,(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1155 24),(R Z4671 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1945,(R (R Z5538 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2726 113),Z6358,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z502,Z4156,Z7798,Z502⟩,⟨Z1380,Z5129,Z1380,Z1380⟩,⟨Z2210,(R (R Z5703 u56 56) u120 120),Z2210,Z2210⟩,⟨Z3012,Z6558,Z3012,Z3012⟩⟩,⟨⟨(R Z748 u16 16),Z4314,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5294 u56 56) u106 106) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5902,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3233 u64 64),Z6756,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7121,(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),Z4535,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1824,Z5437,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6154,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3823,Z7589,Z282⟩,⟨(R u24 Z1206 24),(R (R Z4713 u56 56) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1975,Z5586,Z1975,Z1975⟩,⟨Z2780,Z6396,Z2780,Z2780⟩⟩,⟨⟨Z554,Z4207,Z554,Z554⟩,⟨Z1411,Z5163,Z1411,Z1411⟩,⟨(R u12 Z2246 12),Z5738,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3041,(R Z6594 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4354 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z5325,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2411 109),Z5988,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6811,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,Z7238,(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z4574 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1855,Z5462,Z1855,Z1855⟩,⟨(R u113 Z2602 113),Z6206,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3868,(R Z7699 u99 99),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z5072,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2045 8),Z5619,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2831,Z6436,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z575 12),Z4246,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1444,(R (R Z5204 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u45 Z2301 45),Z5777,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6638,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z923,(R (R Z4408 u56 56) u120 120),Z923,Z923⟩,⟨(R u93 Z1581 93),Z5350,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6018,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3412,(R Z6853 u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7351,(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),Z4616,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,Z5502,Z1871,Z1871⟩,⟨Z2664,Z6252,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z414 1),Z4124,Z7745,(R u1 Z414 1)⟩,⟨Z1349,Z5093,Z1349,Z1349⟩,⟨Z2151,Z5661,Z2151,Z2151⟩,⟨Z2956,Z6524,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4274,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z5816,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6684,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,Z4451,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5375 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z6953,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,Z7066,(R u65 Z24 65)⟩,⟨(R u24 Z994 24),Z4506,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1762 u106 106),Z5418,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2527 49),Z6120,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3797,(R Z7531 u99 99),(R u65 Z226 65)⟩,⟨Z1187,(R (R Z4680 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1951,Z5545,Z1951,Z1951⟩,⟨Z2743,(R Z6366 u99 99),Z2743,Z2743⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4171,Z7806,(R (R Z509 u76 76) u106 106)⟩,⟨Z1385,Z5137,Z1385,Z1385⟩,⟨Z2222,(R (R Z5713 u56 56) u120 120),Z2222,Z2222⟩,⟨Z3018,(R Z6570 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z776,Z4320,Z776,Z776⟩,⟨(R u29 Z1506 29),Z5301,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z5956,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3242 128),Z6769,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7156,(R u1 Z41 1)⟩,⟨Z1017,(R (R Z4539 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1828,Z5442,Z1828,Z1828⟩,⟨Z2574,Z6172,Z2574,Z2574⟩⟩,⟨⟨Z292,Z3843,Z7605,Z292⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z4717 u56 56) u120 120),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u103 Z2012 103),Z5592,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2784 u120 120),Z6412,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z558,Z4216,Z558,Z558⟩,⟨Z1415,Z5178,Z1415,Z1415⟩,⟨Z2253,(R (R Z5743 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3045,Z6606,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4364,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5331,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5994 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3325,Z6831,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z7250,Z88⟩,⟨Z1042,Z4588,Z1042,Z1042⟩,⟨Z1859,(R (R Z5469 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6214,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3876,Z7707,(R u103 Z345 103)⟩,⟨Z1322,Z5076,Z1322,Z1322⟩,⟨(R u103 Z2061 103),Z5638,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2893,Z6496,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z585 12),Z4251,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u124 Z1452 124),Z5211,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3093 124),Z6654,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z927,Z4422,Z927,Z927⟩,⟨(R u93 Z1592 93),(R Z5356 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u128 Z2478 128),Z6030,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3437,Z6863,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3756,Z7370,(R Z139 u99 99)⟩,⟨Z1128,(R Z4651 u106 106),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5511,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2674 124),Z6264,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4131,Z7752,(R u65 Z441 65)⟩,⟨Z1355,Z5100,Z1355,Z1355⟩,⟨Z2157,(R (R Z5668 u56 56) u120 120),Z2157,Z2157⟩,⟨Z2966,(R Z6534 u99 99),Z2966,Z2966⟩⟩,⟨⟨(R Z694 u16 16),(R Z4288 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),Z5258,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R Z5842 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3175,Z6720,Z3175,Z3175⟩⟩,⟨⟨Z970,Z4462,Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5380,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z6072,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z6985,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7011,(R u1 Z6 1)⟩,⟨Z981,Z4470,Z981,Z981⟩,⟨Z1730,Z5389,Z1730,Z1730⟩,⟨(R u113 Z2516 113),Z6082,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z177,Z3762,Z7490,Z177⟩,⟨(R Z1144 u88 88),(R (R (R Z4658 u56 56) u106 106) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5526,Z1924,Z1924⟩,⟨(R u49 Z2693 49),Z6276,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z459,Z4140,(R Z7773 u99 99),Z459⟩,⟨Z1360,Z5113,Z1360,Z1360⟩,⟨Z2189,Z5679,Z2189,Z2189⟩,⟨Z2979,Z6544,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4297 u56 56) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1493 93),Z5271,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z6737,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3602,Z7087,(R u65 Z29 65)⟩,⟨Z999,Z4515,Z999,Z999⟩,⟨(R Z1791 u39 39),Z5429,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),(R Z6136 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3811,Z7542,Z247⟩,⟨(R Z1195 u88 88),(R (R Z4693 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1964,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1964,Z1964⟩,⟨(R Z2757 u56 56),Z6378,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u12 Z515 12),Z4182,Z7835,(R u12 Z515 12)⟩,⟨Z1402,(R Z5150 u106 106),Z1402,Z1402⟩,⟨Z2238,Z5723,Z2238,Z2238⟩,⟨(R u124 Z3031 124),(R Z6578 u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4343 u106 106),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1526,Z5313,Z1526,Z1526⟩,⟨(R u45 Z2385 45),Z5966,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6793,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7185,(R u65 Z62 65)⟩,⟨Z1025,Z4551,Z1025,Z1025⟩,⟨Z1833,(R (R Z5450 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6192,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3853,Z7625,(R Z297 u72 72)⟩,⟨(R u29 Z1267 29),Z4731,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5604 u56 56) u120 120),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2805,Z6422,Z2805,Z2805⟩⟩,⟨⟨(R Z563 u76 76),Z4231,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1425 12),Z5192,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 Z2274 124),(R (R Z5757 u56 56) u120 120),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3082 124),Z6616,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z905,Z4384,Z905,Z905⟩,⟨(R u29 Z1564 29),Z5339,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z6004,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3337,Z6840,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,Z7312,(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4602,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,(R (R (R Z5490 u56 56) u106 106) u120 120),Z1864,Z1864⟩,⟨(R (R Z2650 u56 56) u60 60),Z6226,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,(R Z7735 u99 99),(R u8 Z357 8)⟩,⟨Z1335,Z5082,Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6508,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4262,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1469 29),Z5225,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z5798 u56 56) u106 106) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3098 124),Z6666,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z932,(R Z4442 u106 106),Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),Z5363,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6046,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3456,Z6887,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z7045,(R u1 Z16 1)⟩,⟨Z986,(R Z4487 u106 106),Z986,Z986⟩,⟨Z1737,(R (R Z5404 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2520 113),Z6092,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3767,Z7512,(R Z190 u72 72)⟩,⟨Z1148,(R Z4667 u106 106),Z1148,Z1148⟩,⟨Z1937,Z5533,Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6286,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z4146,(R Z7780 u99 99),Z478⟩,⟨Z1370,(R (R Z5123 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2203,(R (R Z5694 u56 56) u120 120),Z2203,Z2203⟩,⟨(R Z2997 u106 106),Z6552,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z724,Z4308,Z724,Z724⟩,⟨(R u93 Z1497 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3228,Z6750,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,Z7092,(R u65 Z34 65)⟩,⟨Z1003,Z4530,Z1003,Z1003⟩,⟨Z1821,Z5433,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6148,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3818,Z7580,(R u8 Z263 8)⟩,⟨(R Z1199 u88 88),Z4702,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,(R (R Z5577 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2777,Z6386,Z2777,Z2777⟩⟩,⟨⟨Z531,Z4196,Z531,Z531⟩,⟨Z1408,Z5156,Z1408,Z1408⟩,⟨Z2242,(R (R (R Z5734 u56 56) u106 106) u120 120),Z2242,Z2242⟩,⟨(R u124 Z3035 124),(R Z6586 u99 99),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4350,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),Z5318,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2398 45),Z5978,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6801,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,Z7216,(R u65 Z66 65)⟩,⟨Z1035,Z4568,Z1035,Z1035⟩,⟨Z1837,(R Z5457 u106 106),Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R Z6200 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3857,Z7691,(R u8 Z302 8)⟩,⟨(R u93 Z1287 93),(R Z5066 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R (R Z5613 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2828,Z6430,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4237 u56 56) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1440,Z5199,Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R Z5773 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3086 124),Z6632,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z920,(R (R Z4405 u56 56) u120 120),Z920,Z920⟩,⟨(R u29 Z1568 29),Z5343,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6012,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3368,(R Z6848 u99 99),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7344 u99 99),(R u1 Z104 1)⟩,⟨Z1095,(R (R Z4607 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1868 u99 99),(R (R Z5495 u56 56) u120 120),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6242,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z366 8),Z3886,Z7742,(R u8 Z366 8)⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨Z2144,(R Z5656 u106 106),Z2144,Z2144⟩,⟨Z2946,Z6516,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4270,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1475 29),Z5235,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6678,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z958,Z4447,Z958,Z958⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5369 u56 56) u120 120),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2502 49),Z6058,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,Z6949,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z7059 u99 99),(R u65 Z21 65)⟩,⟨Z991,(R (R Z4498 u56 56) u120 120),Z991,Z991⟩,⟨(R Z1759 u106 106),(R (R Z5413 u56 56) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2524 49),Z6114,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R Z7522 u99 99),(R u1 Z201 1)⟩,⟨(R u24 Z1158 24),(R Z4672 u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1946,Z5540,Z1946,Z1946⟩,⟨Z2731,Z6360,Z2731,Z2731⟩⟩,⟨⟨(R Z506 u76 76),(R Z4162 u106 106),Z7801,(R Z506 u76 76)⟩,⟨Z1381,(R Z5131 u106 106),Z1381,Z1381⟩,⟨Z2211,(R (R Z5704 u56 56) u120 120),Z2211,Z2211⟩,⟨Z3015,Z6560,Z3015,Z3015⟩⟩,⟨⟨(R u80 Z755 80),Z4316,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),(R Z5296 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z5930,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3234 u64 64),Z6757,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7138 u99 99),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),Z4536,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1825,Z5438,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6156,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3824,Z7590,Z283⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z4714 u56 56) u120 120),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1976,Z5587,Z1976,Z1976⟩,⟨(R Z2781 u120 120),Z6406,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z555,Z4208,Z555,Z555⟩,⟨Z1412,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1412,Z1412⟩,⟨Z2247,(R (R Z5739 u56 56) u120 120),Z2247,Z2247⟩,⟨Z3042,(R Z6596 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4355 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),Z5327,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5990,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3318,Z6812,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z7240,(R u65 Z70 65)⟩,⟨Z1039,(R (R Z4575 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1856,Z5463,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6208,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3873,(R Z7703 u99 99),(R u103 Z342 103)⟩,⟨Z1304,Z5073,Z1304,Z1304⟩,⟨(R u8 Z2048 8),(R (R Z5621 u56 56) u120 120),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2832 103),Z6440,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z579 12),Z4247,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u124 Z1446 124),Z5207,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2302 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6640,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z924,Z4414,Z924,Z924⟩,⟨(R u93 Z1582 93),Z5352,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2474 80),Z6020,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3432,Z6856,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7355,(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),Z4619,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1879 45),(R (R Z5504 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 Z2668 124),Z6254,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z429,Z4126,Z7746,Z429⟩,⟨Z1350,Z5096,Z1350,Z1350⟩,⟨Z2152,Z5663,Z2152,Z2152⟩,⟨Z2963,Z6526,Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4276,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5248,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z5838 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6696,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z967,Z4452,Z967,Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5376,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6066 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z6960,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7082,(R u65 Z25 65)⟩,⟨(R u24 Z995 24),Z4507,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1763 u106 106),Z5420,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2528 49),Z6128,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R Z7532 u99 99),(R u65 Z227 65)⟩,⟨Z1190,Z4686,Z1190,Z1190⟩,⟨Z1953,(R (R Z5547 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2752,(R Z6368 u99 99),Z2752,Z2752⟩⟩,⟨⟨(R Z510 u106 106),Z4172,Z7808,(R Z510 u106 106)⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨Z2225,Z5716,Z2225,Z2225⟩,⟨(R Z3021 u60 60),(R Z6572 u99 99),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z806 80),Z4322,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z5958,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,(R Z6770 u99 99),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7165,(R u1 Z42 1)⟩,⟨Z1018,(R (R Z4540 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1829,Z5443,Z1829,Z1829⟩,⟨Z2575,Z6180,Z2575,Z2575⟩⟩,⟨⟨Z293,Z3847,Z7606,Z293⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z4718 u56 56) u120 120),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u103 Z2013 103),(R (R Z5594 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2785,(R Z6414 u99 99),Z2785,Z2785⟩⟩,⟨⟨(R Z559 u76 76),Z4220,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1416 12),(R (R Z5179 u56 56) u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2255 12),(R (R Z5748 u56 56) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3051,Z6608,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4367,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5333 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5996 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3326,Z6832,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R Z7258 u99 99),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R Z4595 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R Z5474 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6216,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3877,Z7716,(R u103 Z346 103)⟩,⟨Z1323,Z5077,Z1323,Z1323⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5639 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u49 Z2895 49),(R Z6500 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4252,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1454 124),(R (R Z5218 u56 56) u120 120),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2312 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3094 124),Z6656,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z928,Z4424,Z928,Z928⟩,⟨(R u93 Z1593 93),Z5358,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2479 80),Z6034,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3451,Z6864,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z7371,Z141⟩,⟨Z1139,(R Z4652 u106 106),Z1139,Z1139⟩,⟨(R u109 Z1905 109),(R Z5514 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u120 120),Z6268,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4132,Z7761,(R u65 Z446 65)⟩,⟨Z1356,Z5101,Z1356,Z1356⟩,⟨Z2158,Z5670,Z2158,Z2158⟩,⟨(R Z2967 u60 60),(R Z6536 u99 99),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4291,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5259,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R (R Z5843 u56 56) u106 106) u120 120),Z2329,Z2329⟩,⟨Z3176,Z6723,Z3176,Z3176⟩⟩,⟨⟨Z971,Z4463,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5381,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6074,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,(R Z7001 u99 99),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7012,(R u1 Z7 1)⟩,⟨Z983,Z4471,Z983,Z983⟩,⟨Z1733,(R Z5397 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2517 113),Z6084,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3763,(R Z7492 u99 99),Z183⟩,⟨(R Z1145 u88 88),(R (R (R Z4659 u56 56) u106 106) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1931,(R (R Z5528 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2705,Z6278,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z471 12),Z4142,(R Z7774 u99 99),(R u12 Z471 12)⟩,⟨Z1364,Z5114,Z1364,Z1364⟩,⟨Z2197,(R (R (R Z5689 u56 56) u106 106) u120 120),Z2197,Z2197⟩,⟨(R u124 Z2985 124),Z6546,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4298 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1494 93),Z5272,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5855,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3195 128),Z6740,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7088,(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),Z4516,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,Z5430,Z1818,Z1818⟩,⟨(R u113 Z2549 113),Z6138,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3813,Z7543,(R u8 Z249 8)⟩,⟨(R Z1196 u88 88),(R (R Z4694 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,(R Z5570 u106 106),Z1966,Z1966⟩,⟨Z2768,Z6380,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z518 12),Z4184,Z7844,(R u12 Z518 12)⟩,⟨Z1403,Z5152,Z1403,Z1403⟩,⟨(R Z2239 u99 99),Z5724,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u124 Z3032 124),(R Z6580 u99 99),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4344 u106 106),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),Z5314,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z5968,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6795,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7207,(R u65 Z63 65)⟩,⟨Z1029,Z4554,Z1029,Z1029⟩,⟨Z1834,Z5452,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6194,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z298,Z3854,(R Z7688 u99 99),Z298⟩,⟨Z1278,Z4732,Z1278,Z1278⟩,⟨(R u103 Z2027 103),(R Z5610 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2809 u56 56),Z6424,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z564,Z4232,Z564,Z564⟩,⟨(R u12 Z1427 12),Z5193,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u124 Z2276 124),(R Z5768 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6620,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z906,Z4388,Z906,Z906⟩,⟨(R u29 Z1565 29),Z5340,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6006,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3339,Z6841,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,Z7315,(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4603,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u99 99),(R Z5492 u106 106),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R Z2651 u56 56),Z6228,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3882,(R Z7738 u99 99),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1336,(R (R Z5084 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z5652,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z6510,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4264,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),(R Z5228 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),(R Z5800 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3102 124),Z6668,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z933,(R Z4443 u106 106),Z933,Z933⟩,⟨(R u80 Z1638 80),Z5364,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2497 49),Z6048,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7046,(R u1 Z18 1)⟩,⟨Z988,Z4491,Z988,Z988⟩,⟨Z1750,Z5406,Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z6094,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3769,Z7514,(R Z191 u76 76)⟩,⟨(R u24 Z1149 24),(R Z4668 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1940,(R Z5535 u106 106),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z484,Z4151,(R Z7789 u99 99),Z484⟩,⟨Z1375,Z5125,Z1375,Z1375⟩,⟨Z2206,(R (R Z5698 u56 56) u120 120),Z2206,Z2206⟩,⟨Z2999,Z6554,Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4310,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),Z5283,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3229,Z6751,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3618,Z7093,Z35⟩,⟨Z1004,Z4531,Z1004,Z1004⟩,⟨Z1822,Z5434,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6150,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3820,Z7582,Z267⟩,⟨Z1200,Z4703,Z1200,Z1200⟩,⟨Z1973,(R (R Z5582 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2778,Z6388,Z2778,Z2778⟩⟩,⟨⟨Z550,Z4202,Z550,Z550⟩,⟨Z1409,(R Z5158 u106 106),Z1409,Z1409⟩,⟨Z2243,(R Z5736 u106 106),Z2243,Z2243⟩,⟨Z3037,(R Z6588 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4352,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5322,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z5980,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3306 128),Z6807,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,Z7219,(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z4571,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,Z5459,Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6202,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3861,(R Z7697 u99 99),(R u8 Z308 8)⟩,⟨(R u93 Z1292 93),(R (R Z5069 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5616,Z2041,Z2041⟩,⟨(R u103 Z2829 103),Z6432,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4239 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1441,(R Z5201 u106 106),Z1441,Z1441⟩,⟨(R u45 Z2298 45),Z5774,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3087 124),Z6634,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z921,(R (R Z4406 u56 56) u120 120),Z921,Z921⟩,⟨(R u29 Z1569 29),(R Z5345 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2468 80),Z6014,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3401,(R Z6849 u99 99),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7345,(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),(R (R Z4608 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1869 u99 99),(R (R Z5499 u56 56) u120 120),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u124 Z2662 124),Z6244,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z3958 u56 56) u120 120),Z7743,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨Z2146,Z5658,Z2146,Z2146⟩,⟨Z2952,Z6518,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4272,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1476 29),Z5238,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6680,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z959,Z4448,Z959,Z959⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5371,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2505 49),Z6060,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z6950 u99 99),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z7060,(R u65 Z22 65)⟩,⟨Z992,(R (R Z4499 u56 56) u120 120),Z992,Z992⟩,⟨(R Z1760 u106 106),(R (R Z5414 u56 56) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2525 49),Z6116,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z218,Z3794,Z7523,Z218⟩,⟨Z1161,Z4676,Z1161,Z1161⟩,⟨Z1948,Z5541,Z1948,Z1948⟩,⟨Z2734,Z6362,Z2734,Z2734⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4163 u106 106),Z7803,(R (R Z507 u76 76) u106 106)⟩,⟨Z1383,(R (R Z5134 u56 56) u120 120),Z1383,Z1383⟩,⟨Z2212,Z5707,Z2212,Z2212⟩,⟨Z3016,Z6562,Z3016,Z3016⟩⟩,⟨⟨(R u80 Z756 80),Z4318,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),(R Z5297 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z5934,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3235 u64 64),Z6761,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7143 u99 99),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),(R (R Z4537 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1826,(R (R Z5439 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6160,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z3825,(R Z7597 u99 99),Z290⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z4715 u56 56) u120 120),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u103 Z2006 103),Z5588,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2782 u120 120),Z6408,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z556,Z4210,Z556,Z556⟩,⟨Z1413,(R Z5176 u106 106),Z1413,Z1413⟩,⟨(R u12 Z2249 12),Z5741,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3043,Z6602,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4356 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),Z5329,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),Z5992,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3319,Z6829,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,Z7241,(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),(R (R Z4576 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1857,Z5464,Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z6210,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3874,Z7705,Z343⟩,⟨Z1307,Z5074,Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z5623,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2833 103),Z6444,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z580 12),Z4248,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u124 Z1448 124),Z5208,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2303 45),Z5781,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6644,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z925,Z4416,Z925,Z925⟩,⟨(R u93 Z1590 93),Z5353,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),Z6022,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3433,Z6857,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R Z7362 u99 99),(R u65 Z126 65)⟩,⟨Z1114,Z4620,Z1114,Z1114⟩,⟨(R u45 Z1880 45),(R (R Z5505 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2669 124),Z6256,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4128,Z7748,(R u65 Z434 65)⟩,⟨Z1353,Z5097,Z1353,Z1353⟩,⟨Z2153,(R Z5665 u106 106),Z2153,Z2153⟩,⟨Z2964,Z6528,Z2964,Z2964⟩⟩,⟨⟨Z671,Z4280,Z671,Z671⟩,⟨(R u93 Z1486 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z5839 u56 56) u106 106) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6704,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z968,(R (R Z4455 u56 56) u120 120),Z968,Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5377,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6068 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z6963,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,Z7084,(R u65 Z26 65)⟩,⟨(R u24 Z996 24),Z4508,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1786 u39 39),Z5422,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),Z6130,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,Z7539,(R u65 Z232 65)⟩,⟨Z1191,Z4687,Z1191,Z1191⟩,⟨Z1956,Z5549,Z1956,Z1956⟩,⟨Z2754,Z6374,Z2754,Z2754⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4174 u56 56) u120 120),Z7809,(R (R Z511 u76 76) u106 106)⟩,⟨Z1394,(R Z5141 u106 106),Z1394,Z1394⟩,⟨Z2231,(R Z5718 u106 106),Z2231,Z2231⟩,⟨(R Z3023 u60 60),(R Z6573 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),Z4332,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1508 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2381 u106 106),Z5960,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6771,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,Z7177,(R u1 Z43 1)⟩,⟨Z1019,Z4546,Z1019,Z1019⟩,⟨Z1830,Z5444,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6182,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3848,Z7607,(R Z294 u72 72)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z4719 u56 56) u120 120),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u103 Z2023 103),Z5596,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2786 u120 120),(R Z6416 u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4226 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1418,(R (R Z5183 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u12 Z2257 12),(R (R Z5749 u56 56) u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6610,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z883,Z4368,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5335,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z5998,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,Z6833,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,Z7266,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z4596 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,Z5475,Z1861,Z1861⟩,⟨(R Z2626 u99 99),Z6218,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z347 u72 72),Z3878,Z7725,(R Z347 u72 72)⟩,⟨Z1327,Z5078,Z1327,Z1327⟩,⟨Z2083,(R (R Z5643 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z6502,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4254,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u124 Z1457 124),Z5221,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2313 109),Z5788,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6658,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z929,Z4426,Z929,Z929⟩,⟨(R u93 Z1594 93),(R (R Z5359 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6036,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3452,Z6866,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3759,Z7375,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1140,(R Z4654 u106 106),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R Z5517 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,Z6270,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R Z7769 u99 99),(R u65 Z447 65)⟩,⟨Z1357,Z5103,Z1357,Z1357⟩,⟨Z2159,Z5671,Z2159,Z2159⟩,⟨(R Z2968 u60 60),Z6538,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z696,Z4292,Z696,Z696⟩,⟨(R u93 Z1490 93),(R Z5261 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5848 u56 56) u106 106) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3179 u64 64),Z6724,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z972,Z4464,Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5383 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6076,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R Z7002 u99 99),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3547,Z7029,(R u1 Z10 1)⟩,⟨Z984,Z4476,Z984,Z984⟩,⟨Z1735,(R (R (R Z5399 u56 56) u106 106) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6086,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3764,Z7493,(R (R Z188 u72 72) u76 76)⟩,⟨Z1146,(R (R (R Z4660 u56 56) u106 106) u120 120),Z1146,Z1146⟩,⟨Z1934,Z5530,Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z6280,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4143,(R Z7776 u99 99),(R u12 Z472 12)⟩,⟨Z1368,Z5117,Z1368,Z1368⟩,⟨Z2198,(R Z5691 u106 106),Z2198,Z2198⟩,⟨(R u124 Z2987 124),Z6548,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4300 u56 56) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1495 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z6741,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7089,(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),(R Z4526 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1819,Z5431,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z6142,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3816,Z7544,(R u8 Z261 8)⟩,⟨(R Z1197 u88 88),(R (R Z4695 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R Z5571 u106 106),Z1969,Z1969⟩,⟨Z2769,Z6382,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z519 12),Z4186,Z7846,(R u12 Z519 12)⟩,⟨Z1406,(R (R Z5153 u56 56) u120 120),Z1406,Z1406⟩,⟨(R Z2240 u99 99),(R Z5732 u106 106),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u124 Z3033 124),(R Z6582 u99 99),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4347,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1528 93),Z5316,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z5974,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 Z3300 128),Z6798,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,Z7209,(R u65 Z64 65)⟩,⟨Z1030,Z4556,Z1030,Z1030⟩,⟨Z1835,Z5453,Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z6196,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3855,Z7689,(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),Z5057,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5611,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6426,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u12 Z567 12),Z4235,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1430 12),Z5196,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u124 Z2285 124),(R Z5769 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6624,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z907,(R Z4394 u106 106),Z907,Z907⟩,⟨(R u29 Z1566 29),Z5341,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6008,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3341,Z6842,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,Z7318,(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z4604,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u99 99),(R Z5493 u106 106),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R Z2652 u60 60),Z6238,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3883,(R Z7739 u99 99),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1341,Z5086,Z1341,Z1341⟩,⟨(R u109 Z2128 109),Z5653,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),Z6512,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4266,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,Z6674,Z3105,Z3105⟩⟩,⟨⟨Z934,(R Z4444 u106 106),Z934,Z934⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5366 u106 106),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2499 49),Z6050,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3460,Z6894,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z7054,(R u65 Z19 65)⟩,⟨Z989,Z4492,Z989,Z989⟩,⟨Z1751,Z5407,Z1751,Z1751⟩,⟨Z2522,Z6102,Z2522,Z2522⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3771,Z7516,(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1154 24),(R Z4670 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1943,Z5537,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6352,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z4152,Z7797,Z491⟩,⟨Z1376,Z5128,Z1376,Z1376⟩,⟨Z2209,Z5701,Z2209,Z2209⟩,⟨Z3011,Z6556,Z3011,Z3011⟩⟩,⟨⟨(R Z747 u16 16),Z4313,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5293 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),Z6753,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z7120,(R u1 Z36 1)⟩,⟨Z1005,Z4534,Z1005,Z1005⟩,⟨Z1823,(R Z5436 u106 106),Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6152,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3821,(R Z7588 u99 99),Z281⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4707,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1974,(R (R Z5583 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2779,Z6392,Z2779,Z2779⟩⟩,⟨⟨Z551,Z4203,Z551,Z551⟩,⟨Z1410,(R (R Z5161 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2244,(R Z5737 u106 106),Z2244,Z2244⟩,⟨Z3038,(R Z6592 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4353 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5986,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6810,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,Z7224,(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R (R Z4573 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1840,(R (R Z5460 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z6204,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z340,Z3866,(R Z7698 u99 99),Z340⟩,⟨(R u93 Z1293 93),Z5071,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),(R Z5618 u106 106),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2830 103),Z6434,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4240 u56 56) u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u124 Z1443 124),Z5202,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2300 45),(R (R Z5775 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3088 124),Z6636,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z922,(R (R Z4407 u56 56) u120 120),Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2470 80),Z6016,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3403,(R Z6850 u99 99),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7346,(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),Z4615,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1870,Z5501,Z1870,Z1870⟩,⟨(R u124 Z2663 124),Z6250,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4122,Z7744,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1348,Z5092,Z1348,Z1348⟩,⟨Z2150,(R (R Z5659 u56 56) u120 120),Z2150,Z2150⟩,⟨Z2953,Z6520,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4273,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6682,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,Z4450,Z960,Z960⟩,⟨Z1659,Z5373,Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6062,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z6951,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,Z7061,(R u65 Z23 65)⟩,⟨Z993,(R (R Z4500 u56 56) u120 120),Z993,Z993⟩,⟨Z1761,Z5417,Z1761,Z1761⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,Z7524,(R u65 Z221 65)⟩,⟨Z1186,(R (R Z4679 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1949,(R Z5544 u106 106),Z1949,Z1949⟩,⟨Z2742,Z6364,Z2742,Z2742⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4164 u106 106),Z7805,(R (R Z508 u76 76) u106 106)⟩,⟨Z1384,Z5136,Z1384,Z1384⟩,⟨Z2219,Z5712,Z2219,Z2219⟩,⟨Z3017,Z6564,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z758 80),Z4319,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z5954,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z6768,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7145,(R u1 Z40 1)⟩,⟨Z1009,(R (R Z4538 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1827,Z5441,Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6164,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z291,Z3830,(R Z7598 u99 99),Z291⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z4716 u56 56) u120 120),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u103 Z2011 103),(R Z5591 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2783 u120 120),Z6410,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z557,Z4215,Z557,Z557⟩,⟨Z1414,(R Z5177 u106 106),Z1414,Z1414⟩,⟨(R u12 Z2251 12),Z5742,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3044,Z6604,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4363,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),Z5330,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),(R Z5993 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3320,(R Z6830 u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z87,Z3675,Z7245,Z87⟩,⟨(R Z1041 u88 88),Z4584,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1858,(R Z5466 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2612 113),Z6212,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3875,Z7706,(R u103 Z344 103)⟩,⟨Z1321,Z5075,Z1321,Z1321⟩,⟨(R u103 Z2058 103),(R (R (R Z5634 u56 56) u106 106) u120 120),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2835 u120 120),Z6494,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z581 12),Z4250,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1450,Z5209,Z1450,Z1450⟩,⟨(R u45 Z2305 45),Z5782,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3092 124),Z6648,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z926,Z4420,Z926,Z926⟩,⟨(R u93 Z1591 93),Z5354,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6024,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3434,Z6858,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7363 u99 99),(R u65 Z128 65)⟩,⟨Z1127,(R Z4650 u106 106),Z1127,Z1127⟩,⟨(R Z1894 u39 39),Z5508,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2670,(R Z6260 u99 99),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),Z4130,Z7751,(R u65 Z440 65)⟩,⟨Z1354,(R (R Z5098 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨Z2965,(R Z6533 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),(R Z4286 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),Z5257,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R Z5841 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z6713,Z3158,Z3158⟩⟩,⟨⟨Z969,(R (R Z4456 u56 56) u120 120),Z969,Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5378 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6070,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z6984,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7085,(R u65 Z27 65)⟩,⟨Z997,Z4511,Z997,Z997⟩,⟨(R Z1788 u39 39),(R Z5424 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2530 49),Z6132,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3808,Z7540,(R u65 Z233 65)⟩,⟨Z1193,Z4688,Z1193,Z1193⟩,⟨Z1962,(R Z5552 u106 106),Z1962,Z1962⟩,⟨(R Z2755 u56 56),Z6376,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z512,(R (R Z4175 u56 56) u120 120),Z7810,Z512⟩,⟨Z1395,(R (R Z5144 u56 56) u120 120),Z1395,Z1395⟩,⟨(R Z2236 u99 99),Z5719,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u124 Z3028 124),(R Z6574 u99 99),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4334,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5962,Z2382,Z2382⟩,⟨(R u128 Z3293 128),Z6772,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7180,(R u1 Z44 1)⟩,⟨Z1023,Z4547,Z1023,Z1023⟩,⟨Z1831,Z5445,Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z6184,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3850,Z7609,(R Z295 u72 72)⟩,⟨Z1254,(R (R Z4720 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5597,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2787,Z6418,Z2787,Z2787⟩⟩,⟨⟨(R Z561 u76 76),(R Z4227 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5188 u56 56) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2260 12),Z5752,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3080 124),Z6612,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z894,Z4370,Z894,Z894⟩,⟨(R u29 Z1556 29),(R (R Z5336 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6000,Z2435,Z2435⟩,⟨Z3331,Z6834,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,Z7275,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z4599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,(R (R Z5477 u56 56) u120 120),Z1862,Z1862⟩,⟨Z2628,Z6222,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z354 8),Z3879,(R Z7733 u99 99),(R u8 Z354 8)⟩,⟨Z1328,Z5079,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z5645,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z6504,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4258,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1460 u76 76),Z5222,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2314 109),(R Z5796 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6660,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z930,Z4427,Z930,Z930⟩,⟨(R u93 Z1595 93),Z5361,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6038,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3454,Z6867,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3760,Z7383,(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1142 u88 88),(R Z4655 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5521,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),Z6272,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,(R Z7770 u99 99),(R u65 Z452 65)⟩,⟨Z1358,(R Z5108 u106 106),Z1358,Z1358⟩,⟨Z2160,(R Z5673 u106 106),Z2160,Z2160⟩,⟨(R Z2970 u60 60),Z6540,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z708 80),Z4295,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1491 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z5849 u56 56) u106 106) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),Z6731,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,Z4466,Z979,Z979⟩,⟨Z1712,(R (R Z5386 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6078,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z7009,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36650 ok36650)
