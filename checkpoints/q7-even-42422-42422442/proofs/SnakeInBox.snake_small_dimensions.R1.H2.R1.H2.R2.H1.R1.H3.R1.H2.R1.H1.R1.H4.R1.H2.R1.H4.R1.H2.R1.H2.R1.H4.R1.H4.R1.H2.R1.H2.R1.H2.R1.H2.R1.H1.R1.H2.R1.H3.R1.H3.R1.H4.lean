import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s41359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 7231952430489609371686) (lf 57349)) (node (lf 10330573028832560988180) (lf 963880277192015939) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 7379472340983537303592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 107761266884616) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 22541666230281) (lf 3490133) (lf 1044953867785797712) (lf 22541666230281)) (node (lf 95119098552453) (lf 7084333429808762830864) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 7527136368864564609070) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474265) (lf 8707691942095406694412) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112711552835717) (lf 918813493921603600) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 6641611576436974796824) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 1044920335097200652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 860201) (lf 127553416003606) (lf 860201) (lf 860201))) (node (node (lf 29138736029715) (lf 900827138461597726) (lf 29138736029715) (lf 29138736029715)) (node (lf 4362412049) (lf 7527082315773431414812) (lf 4362412049) (lf 4362412049)) (node (lf 12249124497688531386436) (lf 1107975678689460260) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577880279) (lf 118760544075846) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335443) (lf 3326247) (lf 882806687403638840) (lf 1335443)) (node (lf 972878684850667668) (lf 6420151563962208682000) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 7896026211044618059816) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 7969741112153366380552) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110510650499205) (lf 3473761) (lf 1153051261475323992) (lf 110510650499205)) (node (lf 88859811120685952352403462) (lf 7379562399781945344016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 7527172400960118521908) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 6125057700878335901710) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879765196806) (lf 810737553325326360) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7315234829) (lf 8264961083723387158552) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745223) (lf 134150821625870) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 1062931982679932950) (lf 1941613) (lf 1941613))) (node (node (lf 702645114753925252) (lf 878297596391964716) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11363464596172608782372) (lf 8265105201110486532124) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8707854107422429315212) (lf 1071957876786708536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25502253116) (lf 135254426697816) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 8707755023276515573828) (lf 11074084997)) (node (lf 846763051944411276) (lf 7526974222785304559632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288703129) (lf 7895990184446622285868) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 8560181037701221892104) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 5033287691) (lf 3539321) (lf 5033287691) (lf 5033287691)) (node (lf 57727112241189) (lf 7084252369413516525592) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304824) (lf 7896107289032050409536) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 9932767252) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 756694358065217564) (lf 11745353871) (lf 11745353871)) (node (lf 3154468903) (lf 7084261378811794538524) (lf 3154468903) (lf 3154468903)) (node (lf 128106595147973) (lf 882790749182656534) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958119) (lf 130852890460196) (lf 1958119) (lf 1958119))) (node (node (lf 118207768879251) (lf 1008913530458210348) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 7895981169550786134046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 134153707413574) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 7969741127546529169444) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3293511) (lf 1099009164116344900) (lf 4764852231)) (node (lf 303139) (lf 6715371526736136437776) (lf 303139) (lf 303139)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1153049057083326472) (lf 1663131) (lf 1663131))) (node (node (lf 81000833945388945089052676) (lf 878287698908119056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728185999369) (lf 6420223625954293252120) (lf 57728185999369) (lf 57728185999369)) (node (lf 6778626117) (lf 85221278613512) (lf 6778626117) (lf 6778626117)) (node (lf 7986798631) (lf 8707836061681529323540) (lf 7986798631) (lf 7986798631))) (node (node (lf 79724123619464) (lf 918820090991370268) (lf 79724123619464) (lf 79724123619464)) (node (lf 3154485289) (lf 6715389547731715719196) (lf 3154485289) (lf 3154485289)) (node (lf 7181279307) (lf 15570526312) (lf 7181279307) (lf 7181279307)) (node (lf 16443662547) (lf 127555697705016) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551489900690) (lf 963869282075697204) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104703966975552176150) (lf 7527091324072197799966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 186922882859028) (lf 1071986464089030764) (lf 186922882859028) (lf 186922882859028)) (node (lf 3178765) (lf 8707755005684329529380) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1044926379995037734) (lf 1106053)) (node (lf 84122774184073) (lf 1008916280780783688) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 6641611585233067819048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068102) (lf 127552476479496) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 1071984262045827152) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 8264925050528321617936) (lf 99517413499013) (lf 99517413499013)) (node (lf 499741) (lf 8265042160611307880494) (lf 499741) (lf 499741)) (node (lf 17181712604) (lf 1153040261258608652) (lf 17181712604) (lf 17181712604))) (node (node (lf 7527046280383705464964) (lf 963877532305375248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772000427) (lf 7527055291976643887128) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 698140415144149006) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 135249997512726) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3556974613) (lf 963877533244899358) (lf 3556974613) (lf 3556974613)) (node (lf 11215908652483279650832) (lf 7379517370382741323804) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 12249124497688531337228) (lf 91269867634726) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16577650871) (lf 17181491270) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 872488965) (lf 3375413) (lf 972878680488017976) (lf 872488965)) (node (lf 253979) (lf 7379382255796850196496) (lf 253979) (lf 253979)) (node (lf 3825639449) (lf 8265006128515753967656) (lf 3825639449) (lf 3825639449)) (node (lf 6510288969) (lf 7231952413996934955016) (lf 6510288969) (lf 6510288969))) (node (node (lf 92919001391241) (lf 3342691) (lf 8781713156148537688168) (lf 92919001391241)) (node (lf 100616656707719) (lf 7527172381168909221904) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575583) (lf 8265060178308352278580) (lf 12953575583) (lf 12953575583)) (node (lf 1990891) (lf 7969732108252646506510) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365063) (lf 900803493190197272) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739125925) (lf 8265006119719660945432) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 828747553519894548) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 8781623039076013375510) (lf 7315497005) (lf 7315497005))) (node (node (lf 810733705035423876) (lf 864785697394393132) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973740181) (lf 6715371534432717832222) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040681615) (lf 972885282054144068) (lf 16040681615) (lf 16040681615)) (node (lf 17249001711) (lf 16376463464) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 1044942872669454404) (lf 13221601413)) (node (lf 8117414155484147122316) (lf 6346391609265000529936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992472) (lf 7379508371979579588652) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905540248) (lf 972852292208951304) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174537) (lf 8264843990133075312664) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 8265105220901695832128) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 130851816718356) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140973581) (lf 878296495806578716) (lf 1140973581) (lf 1140973581)) (node (lf 25841409253391) (lf 8264852999531353325596) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 1044920335768289302) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976913) (lf 101166210285606) (lf 7449976913) (lf 7449976913))) (node (node (lf 100615582834823) (lf 900815587818102830) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 7084333437505344225310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 127553751547984) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3350935) (lf 9076545771971115532324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 1062958370958999622) (lf 9597689991)) (node (lf 1351843) (lf 7895963147455695224848) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 8265060173910305767468) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 81373255860236) (lf 14832738461) (lf 14832738461))) (node (node (lf 112709673787531) (lf 878294295977984016) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716168335497) (lf 7379454317788934766616) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907571875973) (lf 1071941932593037320) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 1153049057888632852) (lf 15638257863) (lf 15638257863))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 4362461225) (lf 7895981168451274506268) (lf 4362461225) (lf 4362461225)) (node (lf 13758980235) (lf 1999003) (lf 13758980235) (lf 13758980235)) (node (lf 16309182643) (lf 135252279214136) (lf 16309182643) (lf 16309182643))) (node (node (lf 1253401) (lf 900819991971561526) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 7527136360068471586846) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 8707493781512778776584) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 8560262117887677497380) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 8560262118987189125158) (lf 1597573)) (node (lf 119307280507017) (lf 1008918473160097859) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655861) (lf 8264925063722461151272) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 135249057988616) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 84122371432583) (lf 3391835) (lf 134156257165392) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 7527082309176361648144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 666610815545278478) (lf 843843) (lf 843843))) (node (node (lf 1171471) (lf 702645109250031640) (lf 1171471) (lf 1171471)) (node (lf 8633859947400709554314) (lf 7084360455804573614104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 828747553117241358) (lf 1646665) (lf 1646665)) (node (lf 128108541313192) (lf 7305649325995941199894) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 86321931657363) (lf 878296496611885096) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 7527136358968959959068) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1071947981182058534) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986683961) (lf 15972810832) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 8781713129760258621496) (lf 1409392645)) (node (lf 1269907) (lf 5829873768000938803216) (lf 1269907) (lf 1269907)) (node (lf 3825541145) (lf 7896125290236420390952) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 882780299124572168) (lf 5973286937) (lf 5973286937))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 1099009166800699500) (lf 6198790635083801870468)) (node (lf 8486322024707362447522) (lf 8265060158517142978576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564855) (lf 8265006136212335362102) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 972855590743834638) (lf 1990819) (lf 1990819))) (node (node (lf 10671497359) (lf 963853888912908312) (lf 10671497359) (lf 10671497359)) (node (lf 130304812884109) (lf 7896125281440327368728) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 972862741596012564) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 91270471270436) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47832447000599) (lf 900827139401121836) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 7895963155152276619294) (lf 103916265447589) (lf 103916265447589)) (node (lf 15973564558) (lf 134153573195844) (lf 15973564558) (lf 15973564558)) (node (lf 17181884654) (lf 16376496236) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 140750642348100) (lf 7231862348606289805445)) (node (lf 10551960982613777399830) (lf 7084261372214724771856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516157) (lf 7084369473998944649260) (lf 516157) (lf 516157)) (node (lf 680011) (lf 134149546049544) (lf 680011) (lf 680011))) (node (node (lf 24740957888523) (lf 3506557) (lf 24740957888523) (lf 24740957888523)) (node (lf 2751766537) (lf 6641539518842936737816) (lf 2751766537) (lf 2751766537)) (node (lf 614467) (lf 8265105227498765598796) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 7969732111551181389844) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435957263) (lf 810737553593761820) (lf 5435957263) (lf 5435957263)) (node (lf 131404458746023) (lf 6715371533333206204444) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906121) (lf 13153894427) (lf 128107668906121) (lf 128107668906121)) (node (lf 909393) (lf 130853024677926) (lf 909393) (lf 909393))) (node (node (lf 118208171532435) (lf 918841538044854318) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 8264925058224903012382) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 135250333057104) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 7969822192339821985828) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 8560262136579375169606) (lf 10134610055)) (node (lf 1351717) (lf 6715389541134645952528) (lf 1351717) (lf 1351717)) (node (lf 1400987) (lf 7379508373079091216430) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 90169349013516) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720901) (lf 783715955024183312) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160357) (lf 6420241640352802766872) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 10403020812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 140753864130580) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 532527) (lf 7084333436405832597532) (lf 532527) (lf 532527)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (node (lf 16443654324) (lf 118760409858116) (lf 16443654324) (lf 16443654324))) (node (node (lf 31337759301641) (lf 900825483422752832) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 7896107270340352737310) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 81372987424776) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 9076770951952484466724) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 1099005863568146470) (lf 1597575)) (node (lf 119309428007061) (lf 5756068777307456864272) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 8264952085320225423400) (lf 31339772715033) (lf 31339772715033)) (node (lf 729175) (lf 1098968478158979080) (lf 729175) (lf 729175))) (node (node (lf 110511187370119) (lf 3318163) (lf 8707908156658962727000) (lf 110511187370119)) (node (lf 30239724216359) (lf 7379517363785671557136) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 7379562419573154644020) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 127552879132686) (lf 1925349) (lf 1925349))) (node (node (lf 25840603750411) (lf 878294296514854936) (lf 25840603750411) (lf 25840603750411)) (node (lf 7315234859) (lf 8264952076524132401176) (lf 7315234859) (lf 7315234859)) (node (lf 40136939708425) (lf 972862741193359374) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 828744800177422358) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 900827139132686376) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 7896107269240841109532) (lf 16308920467) (lf 16308920467)) (node (lf 1062970472097464516) (lf 891813891691561016) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 206716105588792) (lf 127557845188696) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 140753864425528) (lf 4630683653)) (node (lf 1279055281468424212) (lf 6641530507245635469328) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 106115288719529) (lf 6715398563727063498796) (lf 106115288719529) (lf 106115288719529)) (node (lf 5973286937) (lf 1098986070345285640) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379454317793767399558) (lf 3408249) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1384489) (lf 6346382606463792283672) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 90169885884436) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222795) (lf 1008913529116033048) (lf 11745222795) (lf 11745222795)) (node (lf 1062952877763674252) (lf 6346391615862070296604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57730333745161) (lf 10403102742) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307430383788) (lf 11006509092) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 47832447049751) (lf 963864884028997667) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 6715389548831227346974) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535388905489) (lf 972886381565771846) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248821441) (lf 135255903092846) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 8707908145663846449220) (lf 2617319431)) (node (lf 855771350710796430) (lf 8264852992934283558928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516123) (lf 7379562415175108132908) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 1153040260990173192) (lf 1810635) (lf 1810635))) (node (node (lf 42334217707533) (lf 684626312694005776) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112224777) (lf 7526983234382605828120) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 10402988040) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 972858889278717972) (lf 7047274535) (lf 7047274535))) (node (node (lf 5435957257) (lf 864780749122306076) (lf 5435957257) (lf 5435957257)) (node (lf 1071952929991475342) (lf 7895963154052764991516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560262138234951729288) (lf 655387) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860241) (lf 107764488110136) (lf 860241) (lf 860241))) (node (node (lf 118209782210711) (lf 864790095440904244) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 186922882973764) (lf 140751985139800) (lf 186922882973764) (lf 186922882973764)) (node (lf 3211529) (lf 7969876235535350530084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3375445) (lf 8707908146763358076998) (lf 13355901063)) (node (lf 88255274378863047984037892) (lf 7895981161854204739600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 7379517380278345973806) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 127552744914956) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 112710479126669) (lf 864770297789153296) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936279962468516) (lf 7379472332187444281368) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736550504451858498) (lf 882790748511567884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908841) (lf 107762206408726) (lf 1908841) (lf 1908841))) (node (node (lf 14161436819) (lf 819741998096760862) (lf 14161436819) (lf 14161436819)) (node (lf 368681) (lf 8264925057125391384604) (lf 368681) (lf 368681)) (node (lf 59928820162629) (lf 972867689868099620) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986896951) (lf 16376168516) (lf 7986896951) (lf 7986896951))) (node (node (lf 48929945329673) (lf 1008913531800387648) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 8265105202209998159902) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 7969669054559328321544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3424537) (lf 1153049058962374692) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 828753596270444582) (lf 90119)) (node (lf 84628054252196339615170568) (lf 963880284506996808) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 7527046293573482151976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 108860778528776) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 40133852274697) (lf 3539285) (lf 134154914824272) (lf 40133852274697)) (node (lf 125905692598437) (lf 7379481334988652527632) (lf 125905692598437) (lf 125905692598437)) (node (lf 499765) (lf 7896071250339426730030) (lf 499765) (lf 499765)) (node (lf 140752589652184) (lf 972854491232206860) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112711552966797) (lf 918841536031588368) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154485291) (lf 6715398552731947221016) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 1062934733606715404) (lf 14430052551) (lf 14430052551)) (node (lf 7047028777) (lf 129752439291926) (lf 7047028777) (lf 7047028777))) (node (node (lf 1946329107) (lf 918821190502998046) (lf 1946329107) (lf 1946329107)) (node (lf 532521) (lf 7896017197248293535772) (lf 532521) (lf 532521)) (node (lf 12248998395249496195084) (lf 828753601303609382) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577880247) (lf 127556637229126) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3457325) (lf 7969876246530466807864) (lf 1597587)) (node (lf 972878684850667656) (lf 6641512492847125954576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543157) (lf 8264961092519480180776) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 8707610875103090622472) (lf 5973401673) (lf 5973401673))) (node (node (lf 92919001325701) (lf 3490145) (lf 1099009165458522200) (lf 92919001325701)) (node (lf 100617059377319) (lf 7527136352371890192400) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 7896107282434980642868) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 6789140487533087719438) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 864774695634100248) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 10403086356) (lf 48933166964745) (lf 48933166964745)) (node (lf 893005) (lf 1071939182068891670) (lf 893005) (lf 893005))) (node (node (lf 810733705035423890) (lf 810742501865848876) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11363464596172608782356) (lf 6346436652957855711262) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1062970472097415308) (lf 891820488761327684) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3113020) (lf 17181638744) (lf 3113020) (lf 3113020)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 1098987173883461700) (lf 13221568645)) (node (lf 990878240020267148) (lf 7895909104260166680592) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101716973658265) (lf 8264925065921484406828) (lf 101716973658265) (lf 101716973658265)) (node (lf 123159866687688) (lf 8707754990291166740488) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 3825541159) (lf 7379400274593406222360) (lf 3825541159) (lf 3825541159)) (node (lf 1153027620231151800) (lf 8265042170506912530496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 118757188632596) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 878294296783290396) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154436111) (lf 7379409283991684235292) (lf 3154436111) (lf 3154436111)) (node (lf 110514274869385) (lf 891797948437413910) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 16375906340) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301511) (lf 819750800632234030) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 8264916051025648255006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750363153) (lf 1107994370387132486) (lf 53331750363153) (lf 53331750363153)) (node (lf 3219847) (lf 8560036937906308562980) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3342663) (lf 1153052359644790852) (lf 2617434119)) (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 1548459) (lf 7896107278036934131756) (lf 1548459) (lf 1548459)) (node (lf 120960373571738) (lf 1153051256106614792) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 81000834017446539126980612) (lf 711647910458277904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716168335525) (lf 6641584554839210524696) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 972862740790706184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1098997066267033620) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731948684) (lf 918841536836894748) (lf 9731948684) (lf 9731948684)) (node (lf 4362461229) (lf 7084324429206577840156) (lf 4362461229) (lf 4362461229)) (node (lf 5167996939) (lf 15838576667) (lf 5167996939) (lf 5167996939)) (node (lf 16443662515) (lf 129754720993336) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 1008905283517022260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 7896026205547059920926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 134156391768174) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 1098987171735978020) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 134151559315494) (lf 1138821)) (node (lf 101715094462613) (lf 963882476215304259) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 7084333443002902364200) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 129751499767816) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 134155988697168) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 6715425569931664982032) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 7896125293534955274286) (lf 12953559221) (lf 12953559221)) (node (lf 17181712600) (lf 1153051256375050252) (lf 17181712600) (lf 17181712600))) (node (node (lf 7527046286980976582794) (lf 1008885487811190800) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452171) (lf 7895990173451506008088) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 10403037198) (lf 15503909063) (lf 15503909063)) (node (lf 128108541542568) (lf 17181098006) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1946329093) (lf 1008893184392585246) (lf 1946329093) (lf 1946329093)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 972868789379727398) (lf 130305886871749) (lf 130305886871749)) (node (lf 1112522164304265398) (lf 14496235600) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1044936275599687736) (lf 1409359877)) (node (lf 221203) (lf 7526956208386795044880) (lf 221203) (lf 221203)) (node (lf 35737953443865) (lf 7527172394363048755240) (lf 35737953443865) (lf 35737953443865)) (node (lf 794713) (lf 7305739390291907379208) (lf 794713) (lf 794713))) (node (node (lf 110511187435657) (lf 3285391) (lf 1153051262549065832) (lf 110511187435657)) (node (lf 100617059360903) (lf 7896107262643771342864) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581247) (lf 8265105214304626065460) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 1098968478561632270) (lf 1925315) (lf 1925315))) (node (node (lf 96216999387271) (lf 900827138058944536) (lf 96216999387271) (lf 96216999387271)) (node (lf 130303739125901) (lf 7527172385566955733016) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 882790749048438804) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307900154029) (lf 1098997066401251350) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 864785690951942188) (lf 1237015) (lf 1237015)) (node (lf 134702591025331) (lf 7084306415907579953182) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040648847) (lf 1044942876092203076) (lf 16040648847) (lf 16040648847)) (node (lf 17249001663) (lf 135255500439656) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 1062957271447371844) (lf 11074183301)) (node (lf 1302559) (lf 6420178585559972954128) (lf 1302559) (lf 1302559)) (node (lf 833265998702641304) (lf 7527082324569524437036) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123159866572952) (lf 1044909887320621064) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999399) (lf 6198817661073102192664) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441906360) (lf 7896125307828606435400) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 16375775252) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 783715955829489692) (lf 44531361898509) (lf 44531361898509)) (node (lf 96218744414351) (lf 6346436651858344083484) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 11007123492) (lf 128107668906181) (lf 128107668906181)) (node (lf 909421) (lf 11140726822) (lf 909421) (lf 909421))) (node (node (lf 118207768879239) (lf 900827139535339566) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 7379481342685233922078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 129752774836304) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 1153012775078117412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 1071965570347958342) (lf 10134560903)) (node (lf 1368227) (lf 8264898028930557345808) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 8265105209906579554348) (lf 1564827) (lf 1564827)) (node (lf 123160135041180) (lf 666609716033650700) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 95118293049483) (lf 774708755769425936) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160359) (lf 7527028270378879615000) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840311429) (lf 698136016963354636) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257831) (lf 1099008061383475220) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 1008892084880957468) (lf 1543675923) (lf 1543675923)) (node (lf 3154452497) (lf 8264916049926136627228) (lf 3154452497) (lf 3154452497)) (node (lf 1925323) (lf 16509747227) (lf 1925323) (lf 1925323)) (node (lf 1108019665060905138) (lf 17181376568) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 13745439023113) (lf 918834384642424867) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 7896071241543333707806) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 9076428662987640897544) (lf 65426915254295) (lf 65426915254295)) (node (lf 3244303) (lf 8707836070477622345764) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 8707836071577133973542) (lf 1138823)) (node (lf 119309428007063) (lf 1008918479804039244) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558569) (lf 7084360464600666636328) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 17180983304) (lf 1777753) (lf 1777753))) (node (node (lf 92918464454791) (lf 3440987) (lf 140753326932048) (lf 92918464454791)) (node (lf 8412526037914533249156) (lf 7896017190651223769104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058205) (lf 7527091336166825705524) (lf 12685058205) (lf 12685058205)) (node (lf 843811) (lf 90169483231246) (lf 843811) (lf 843811))) (node (node (lf 17043571204107) (lf 878287699444989976) (lf 17043571204107) (lf 17043571204107)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 882790748645785614) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108407095464) (lf 8560027923010472411158) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 99516071190675) (lf 783718705078321192) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 7896071240443822080028) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 134151559929894) (lf 121509793800333) (lf 121509793800333)) (node (lf 7047159865) (lf 1998928) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 1099008063799394360) (lf 2483134469)) (node (lf 1269899) (lf 6198808649475800924176) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 8265060171711282511912) (lf 106115288719541) (lf 106115288719541)) (node (lf 729113) (lf 7969876220142187741192) (lf 729113) (lf 729113))) (node (node (lf 7379382255801213173892) (lf 3211639) (lf 1153052362329145452) (lf 7379382255801213173892)) (node (lf 8486285992611741450374) (lf 8265105194513416765456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 7527172402059630149686) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 140753864081422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745239183) (lf 963877532842246168) (lf 11745239183) (lf 11745239183)) (node (lf 846771849111306380) (lf 8265060162915189489688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333810761) (lf 1044920335634071572) (lf 57730333810761) (lf 57730333810761)) (node (lf 1067481769849749676) (lf 101166076067876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650327059) (lf 918828892922937388) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447573) (lf 8264898036627138740254) (lf 103916265447573) (lf 103916265447573)) (node (lf 15973531790) (lf 1107993270875504708) (lf 15973531790) (lf 15973531790)) (node (lf 17181884606) (lf 135255768875116) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1105927) (lf 3227973) (lf 8560262135479863541828) (lf 1105927)) (node (lf 10551960982613777399822) (lf 7379409277394614468624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499763) (lf 7379517379178834346028) (lf 499763) (lf 499763)) (node (lf 679963) (lf 140746615816200) (lf 679963) (lf 679963))) (node (node (lf 42333143932939) (lf 3539325) (lf 42333143932939) (lf 42333143932939)) (node (lf 7046766629) (lf 6715326495137909162008) (lf 7046766629) (lf 7046766629)) (node (lf 680003) (lf 698134917183275016) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 8707601874500905631764) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 810733699330375708) (lf 1140957193) (lf 1140957193)) (node (lf 131403384938639) (lf 7084306414808068325404) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258756) (lf 13154607172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315726417) (lf 16375922726) (lf 7315726417) (lf 7315726417))) (node (node (lf 118209782145171) (lf 1008901984982138926) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 17181139024) (lf 16309182611) (lf 16309182611)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3178833) (lf 8707836089169320017990) (lf 11208351879)) (node (lf 29140078370853) (lf 7084324422609508073488) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295240175770) (lf 7527082325669036064814) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 101164465455116) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 878297594512916496) (lf 95117487743109) (lf 95117487743109)) (node (lf 128104447385737) (lf 6641602569237720039448) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 738675560435449868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 90170020102166) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 774706001822973982) (lf 14161191059) (lf 14161191059)) (node (lf 385041) (lf 7379481341585722294300) (lf 385041) (lf 385041)) (node (lf 44535388921925) (lf 828752501791981604) (lf 44535388921925) (lf 44535388921925)) (node (lf 134706416615604) (lf 127556503011396) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48929945346057) (lf 918839882200670272) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 8265042151815214858270) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 666607517010395144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 1153040262869221412) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1153049059096592422) (lf 1204363)) (node (lf 119309428007049) (lf 5829855753602429288464) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655849) (lf 7084369471799921393704) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 7231871349203642138632) (lf 5973401625) (lf 5973401625))) (node (node (lf 110512261111943) (lf 3375457) (lf 1099005866923589720) (lf 110512261111943)) (node (lf 88858040197222780681601030) (lf 7527091316375616405520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 7527136372163099492404) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 130851414065166) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750407) (lf 774708756306296856) (lf 25840603750407) (lf 25840603750407)) (node (lf 24741897609229) (lf 7084369463003828371480) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852103) (lf 1044920335231418382) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 7969822184643240591382) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 918841537642201128) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 8265042150715703230492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990904631520952460) (lf 101165472284728) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693418338057388088) (lf 129756868477016) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 891820483728162884) (lf 4630814725)) (node (lf 1279055281468424204) (lf 6715317483540607893520) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 106115288719513) (lf 7084333445201925619756) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509769) (lf 1153029265873731592) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 7379454317793767399556) (lf 3424633) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 2751782949) (lf 6420169582758764707864) (lf 2751782949) (lf 2751782949)) (node (lf 1441187619047702584) (lf 8265060179407863906358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 91269397528596) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911367) (lf 734173611149213724) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 6420178592157042720796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135754527527676485877828) (lf 738675561106538518) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1957999) (lf 118758262374436) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 963877534184423468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 7084324430306089467934) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223437) (lf 1044943975603830854) (lf 6510223437) (lf 6510223437)) (node (lf 17248813248) (lf 16510779510) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1153049061109858372) (lf 4764803079)) (node (lf 87421510402190) (lf 6346436645261274316816) (lf 87421510402190) (lf 87421510402190)) (node (lf 417835) (lf 7527136367765052981292) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 8707908112678497615880) (lf 1810587) (lf 1810587))) (node (node (lf 42333143932933) (lf 878285499884830736) (lf 42333143932933) (lf 42333143932933)) (node (lf 3825541129) (lf 7895918115857467949080) (lf 3825541129) (lf 3825541129)) (node (lf 1728707) (lf 738675560167014408) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 1071938082557263892) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 864776894858919964) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 8264898035527627112476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1044953874296258696) (lf 1269840) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1657385143260479568) (lf 108863999754296) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 118209782145159) (lf 864790088998453300) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 8264952079822667284510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531272257321074708) (lf 1062977065811017832) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3227913) (lf 8560172045895129923620) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1153049061244076102) (lf 13356032135)) (node (lf 88255274414891845003001860) (lf 8264916043329066860560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 7527091332868290822190) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818520) (lf 129751768203276) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 112711552868493) (lf 900799095143686160) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044928033423917192) (lf 7527046284777389129752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12027664485213765386246) (lf 891797947766325260) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 860263) (lf 108861718052886) (lf 860263) (lf 860263))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362444817) (lf 6715425576528734748700) (lf 4362444817) (lf 4362444817)) (node (lf 44535388872717) (lf 1044925283906158628) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 135253084520516) (lf 7986798647) (lf 7986798647))) (node (node (lf 48932092846101) (lf 918844280247222307) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802505322663) (lf 6420241649148895789096) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 90169080578056) (lf 119311441748167) (lf 119311441748167)) (node (lf 3490073) (lf 1099008062457217060) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155655) (lf 3522845) (lf 8560118003799113007142) (lf 155655)) (node (lf 10330573028832560988168) (lf 1008916274136809507) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 7895981175048344272936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 9127460872) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 140751984590928) (lf 79790579942186610048679940)) (node (lf 99517145063557) (lf 7527055287578597376016) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 15101296856) (lf 1062926485121794060) (lf 15101296856) (lf 15101296856))) (node (node (lf 6346382602072256233604) (lf 963849490866135056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 7084333434206809341976) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 1071941932861472780) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 130851950936086) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004497941) (lf 918841536971112478) (lf 29139004497941) (lf 29139004497941)) (node (lf 335889) (lf 8264952078723155656732) (lf 335889) (lf 335889)) (node (lf 12249124497688531386380) (lf 882796796832153638) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577781975) (lf 16376184902) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 891813886658396216) (lf 7158066364012550996100)) (node (lf 972878684850651272) (lf 6715299469142098378768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 7527136365566029725736) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106505241) (lf 1098969577670623240) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 110511187370117) (lf 3514795) (lf 1108019663248212056) (lf 110511187370117)) (node (lf 96218610196615) (lf 7896071233846752313360) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575607) (lf 8265042163909842763828) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 7231862345302922264590) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387275) (lf 864774695835664408) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238057828838834188) (lf 7527136356769936703512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729259986953) (lf 738675560972320788) (lf 57729259986953) (lf 57729259986953)) (node (lf 892973) (lf 140747555340310) (lf 892973) (lf 892973))) (node (node (lf 810731505810817156) (lf 810742495423397932) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363464596172608667668) (lf 6420223629252828135454) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16040681671) (lf 107757508788251) (lf 16040681671) (lf 16040681671)) (node (lf 25502253116) (lf 129757942218856) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 1153030369411907652) (lf 10000375941)) (node (lf 990895282651873428) (lf 8264843985735028801552) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288604825) (lf 6715425585324827770924) (lf 106115288604825) (lf 106115288604825)) (node (lf 123159866687640) (lf 1098987169856929800) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 2751782921) (lf 7526974227183351070744) (lf 2751782921) (lf 2751782921)) (node (lf 1153027620231151800) (lf 7896125303430559924288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 127553281785876) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 774708756574732316) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 7526983236581629083676) (lf 7449468967) (lf 7449468967)) (node (lf 128107668906183) (lf 85222218137622) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911023) (lf 135250937036836) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985504407) (lf 864786796906020910) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 6641611579735509680158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436416017) (lf 140750777180230) (lf 5436416017) (lf 5436416017)) (node (lf 3293443) (lf 8707610890496253411364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3408201) (lf 972886377069412422) (lf 4764917767)) (node (lf 352291) (lf 7379454313390888255504) (lf 352291) (lf 352291)) (node (lf 1548443) (lf 8265042159511796252716) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 140753864032264) (lf 15101305037) (lf 15101305037))) (node (node (lf 86321394720907) (lf 878288798419763216) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919941079177) (lf 6715371531134182948888) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840344261) (lf 1044920334828765192) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 8707908119275567382548) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731948680) (lf 963859940924637212) (lf 9731948680) (lf 9731948680)) (node (lf 3154485265) (lf 7379472334386467536924) (lf 3154485265) (lf 3154485265)) (node (lf 1679563) (lf 15838961772) (lf 1679563) (lf 1679563)) (node (lf 16577880275) (lf 130854232637496) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900678) (lf 1008905279020490804) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 8264961087021922041886) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 76974940848136) (lf 48934106587207) (lf 48934106587207)) (node (lf 3244301) (lf 9076689887159191650340) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1107976775717748774) (lf 1204357)) (node (lf 119307280507029) (lf 963882483530252364) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558581) (lf 7379481348182792060968) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108004270019068054) (lf 130851011411976) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 79791760605869320014209030) (lf 3539287) (lf 140753058463824) (lf 79791760605869320014209030)) (node (lf 6641602578041397330052) (lf 7084360451406527102992) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 8265060175009817395246) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 81373390077966) (lf 843877) (lf 843877))) (node (node (lf 7527046286980775231620) (lf 1008913528579162128) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15772016811) (lf 8264925054926368129048) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 738675560569667598) (lf 14430036103) (lf 14430036103)) (node (lf 1049465172316979368) (lf 6125057705276382412822) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3557007381) (lf 1008913529518686238) (lf 3557007381) (lf 3557007381)) (node (lf 3691421747) (lf 8264961085922410414108) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 1044926383417786406) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986815065) (lf 15570108496) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 1098997068682952760) (lf 2483101701)) (node (lf 1286299) (lf 7895891089861657165840) (lf 1286299) (lf 1286299)) (node (lf 4362543145) (lf 7896107275837910876200) (lf 4362543145) (lf 4362543145)) (node (lf 6510288921) (lf 828737103596027912) (lf 6510288921) (lf 6510288921))) (node (node (lf 110512261177481) (lf 3408241) (lf 1108019664321953896) (lf 110512261177481)) (node (lf 127005875364007) (lf 8265042144118633463824) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 7379562420672666271798) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 9076536752677232869390) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 918817891968114712) (lf 9731956871) (lf 9731956871)) (node (lf 130304812884133) (lf 7896107267041817853976) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745221) (lf 891797948303196180) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307497500845) (lf 8707908120375079010326) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650343447) (lf 900814494413422636) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573477) (lf 7379454321087469649950) (lf 134702322573477) (lf 134702322573477)) (node (lf 15973564614) (lf 1062957274601717828) (lf 15973564614) (lf 15973564614)) (node (lf 17248936127) (lf 17181769832) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 1071964470836330564) (lf 13221666949)) (node (lf 10551816850382935736334) (lf 6641539514444890226704) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 864792845495894168) (lf 7896017206044386557996) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778323) (lf 1062924286098538504) (lf 778323) (lf 778323))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 8265060189303468556360) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 135249863294996) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140973577) (lf 783712101566103580) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971431) (lf 6420223628153316507676) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502109321) (lf 11141341222) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944145) (lf 118758396592166) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782161559) (lf 918829992434565166) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 7527055295275178770462) (lf 1499191) (lf 1499191)) (node (lf 712787) (lf 130852286480464) (lf 712787) (lf 712787)) (node (lf 3449251) (lf 7231952429390097743908) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 134153706799174) (lf 11208302727)) (node (lf 1400995) (lf 6420241635954756255760) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 6715425586424339398702) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 7969669056758351577100) (lf 6510338135) (lf 6510338135))) (node (node (lf 112710479093899) (lf 774698305241579536) (lf 112710479093899) (lf 112710479093899)) (node (lf 128104447402121) (lf 7895963151853741735960) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878649893058) (lf 698139315498287116) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 1153051256911921172) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 1008913529384468508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 385065) (lf 6641611578635998052380) (lf 385065) (lf 385065)) (node (lf 1663115) (lf 16510050422) (lf 1663115) (lf 1663115)) (node (lf 16443654372) (lf 108864805060676) (lf 16443654372) (lf 16443654372))) (node (node (lf 31337759301653) (lf 1008906378532118582) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 8265006123018195828766) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 78074452492296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 8781623046772594769956) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1098997067474993190) (lf 1204359)) (node (lf 101715094446217) (lf 1008923970718318659) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 7527082322370501181480) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288983) (lf 7969732104954111623176) (lf 6510288983) (lf 6510288983))) (node (node (lf 110510650499207) (lf 3473755) (lf 134156391399504) (lf 110510650499207)) (node (lf 8412526040113556504708) (lf 8264952072126085890064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 91268994875406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 17043571204103) (lf 711652308504789016) (lf 17043571204103) (lf 17043571204103)) (node (lf 3020251173) (lf 7527082313574408159256) (lf 3020251173) (lf 3020251173)) (node (lf 48933166964805) (lf 891797947900542990) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 9076536757075279380502) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626131) (lf 810740302842593320) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 8265006121918684200988) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1107976778201088038) (lf 130305886822541) (lf 130305886822541)) (node (lf 206716105719896) (lf 16509747280) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 1153051259327840312) (lf 4630618117)) (node (lf 1286173) (lf 6346382602065745772560) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 8265105207707556298792) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288969) (lf 8560172030501967134728) (lf 6510288969) (lf 6510288969))) (node (node (lf 7379454313395251101828) (lf 3252619) (lf 140753999134838) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 5829873772398985314328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564847) (lf 7896107283534492270646) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 82473304375316) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 1008889885857439768) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763674276) (lf 8265105198911463276568) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933703852041) (lf 1071941933398343700) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307833036972) (lf 107763145932836) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 30238650327047) (lf 918828887084392492) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702859493557) (lf 6420241643651337650206) (lf 134702859493557) (lf 134702859493557)) (node (lf 130855441318030) (lf 140750642962500) (lf 130855441318030) (lf 130855441318030)) (node (lf 17181819070) (lf 17181802604) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1098997069488259140) (lf 1006706695)) (node (lf 86441664369572064459407374) (lf 7526983229984559317008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499739) (lf 7527091331768779194412) (lf 499739) (lf 499739)) (node (lf 1558297153620230170) (lf 8560262102494514708488) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 31338833158153) (lf 7084261376612771282968) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 698136016694919176) (lf 1614019) (lf 1614019)) (node (lf 9003074085041038983332) (lf 747678907372978196) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44531361882121) (lf 819744752848519196) (lf 44531361882121) (lf 44531361882121)) (node (lf 855780147877691534) (lf 7379454319987958022172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 972888033719779464) (lf 13288128539) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 893033) (lf 135251071254566) (lf 893033) (lf 893033))) (node (node (lf 100615985488007) (lf 1008901980485607470) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 7379508364282998194206) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089988771729391762) (lf 1044953871208480856) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3383707) (lf 9076626836764408348708) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 1098997069622476870) (lf 13355835527)) (node (lf 88253503491431971867082756) (lf 7379472327789397770256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 53332690018385) (lf 107761535320076) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787525) (lf 810727102260609040) (lf 112709673787525) (lf 112709673787525)) (node (lf 128105521160329) (lf 6715389545532692463640) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026932878448541828) (lf 747682759690207244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 91269531746326) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 810734798842003486) (lf 12013723795) (lf 12013723795)) (node (lf 4362444841) (lf 7527055294175667142684) (lf 4362444841) (lf 4362444841)) (node (lf 59928551710789) (lf 882795697320525860) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443539636) (lf 129755526299716) (lf 16443539636) (lf 16443539636))) (node (node (lf 48932092846103) (lf 963875879145463872) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968418983) (lf 7896125284738862252062) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 82472499068936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3375385) (lf 8781695104366632828964) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 140753864278054) (lf 1335435)) (node (lf 828746454143238280) (lf 6198790635077291409424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655833) (lf 7379517376979811090472) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348809) (lf 7305658325498614562824) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 84122371432581) (lf 3408225) (lf 1153049062452035672) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 7896026197850478526480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 7896071253637961613364) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 135249460641806) (lf 1876163) (lf 1876163))) (node (node (lf 81604190059559036492267526) (lf 783715955561054232) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3020201997) (lf 7527091320773662916632) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874311) (lf 1062934733740933134) (lf 57729796874311) (lf 57729796874311)) (node (lf 15772246187) (lf 882787995705966614) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626117) (lf 1008913530189774888) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 7896125283639350624284) (lf 1482805) (lf 1482805)) (node (lf 1062962225558880396) (lf 972878684984377400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206715166064696) (lf 130856380121176) (lf 206715166064696) (lf 206715166064696)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 7969885260326791331908) (lf 9463472261)) (node (lf 10478020865789331144716) (lf 7084252365015470014480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107875993) (lf 7379481350381815316524) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709622509721) (lf 891787498379329544) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 31338833174565) (lf 6641530511643681980440) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 8265105215404137693238) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 101165002326036) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480967) (lf 711654507528044572) (lf 10671480967) (lf 10671480967)) (node (lf 1062952877763625100) (lf 6641539521041959993372) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 99135164195684672269221896) (lf 747682760361295894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1958123) (lf 127554355527716) (lf 1958123) (lf 1958123))) (node (node (lf 87421443301523) (lf 1008900885470511148) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460757) (lf 7379472335485979164702) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750395921) (lf 1062958374113345606) (lf 53331750395921) (lf 53331750395921)) (node (lf 3162371) (lf 2097396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 1099008064604700740) (lf 1543626759)) (node (lf 104464276209814) (lf 6420223621556246741008) (lf 104464276209814) (lf 104464276209814)) (node (lf 11584834534455200006170) (lf 7896071249239915102252) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 8781695088973470040072) (lf 1728715) (lf 1728715))) (node (node (lf 42334217805837) (lf 734172510832263184) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046897705) (lf 8264852997332330070040) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 747682759421771784) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 134150351355924) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724123619464) (lf 900805692213452828) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044953874296242312) (lf 14496235547) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986896979) (lf 12348686392) (lf 7986896979) (lf 7986896979))) (node (node (lf 6715326495144419672198) (lf 918833285130780707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 7084369466302363254814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 186922882973716) (lf 1071984265065775208) (lf 186922882973716) (lf 186922882973716)) (node (lf 3293449) (lf 7969885242734605287460) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1153051260267364422) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 6641611572038928285712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532541) (lf 8264961095818015064110) (lf 532541) (lf 532541)) (node (lf 193520556818512) (lf 135249326424076) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 95118293049477) (lf 900827137522073616) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936279962468488) (lf 7895981166252251250712) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027736542807803314182) (lf 85221547048972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 860261) (lf 10066984982) (lf 860261) (lf 860261))) (node (node (lf 1220629) (lf 900809546275553310) (lf 1220629) (lf 1220629)) (node (lf 532525) (lf 7084360458003596869660) (lf 532525) (lf 532525)) (node (lf 59928820162573) (lf 1062939682415673380) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986667575) (lf 17181474884) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846089) (lf 918844280247222339) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968320663) (lf 6641602578033813061672) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 91268592222216) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375389) (lf 1153051257985663012) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 972868784883367974) (lf 77978150488493595035746308)) (node (lf 10330573028832560971784) (lf 1008916274136809539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 8264916056523206393896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 118756383326216) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 1062977062656868432) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 7895990169053459496976) (lf 125906229469349) (lf 125906229469349)) (node (lf 499757) (lf 7527172397661583638574) (lf 499757) (lf 499757)) (node (lf 140752589652184) (lf 140746884251660) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7526974222789667537028) (lf 963849490866397200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234443) (lf 7379481339386699038744) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 134150821609484) (lf 13490512007) (lf 13490512007)) (node (lf 128108474212521) (lf 16375791638) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1946361877) (lf 963857187447791646) (lf 1946361877) (lf 1946361877)) (node (lf 532497) (lf 7084369465202851627036) (lf 532497) (lf 532497)) (node (lf 12249124496039062568972) (lf 891803996086911014) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781943) (lf 135253218738246) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3244337) (lf 7969885253729721565240) (lf 1089541)) (node (lf 237595) (lf 7084234350616960499728) (lf 237595) (lf 237595)) (node (lf 3825639465) (lf 7896071247040891846696) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 1153012773199069192) (lf 5973401625) (lf 5973401625))) (node (node (lf 110512261111941) (lf 3539297) (lf 140753864687704) (lf 110512261111941)) (node (lf 127005338443943) (lf 8265006115321614434320) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575599) (lf 7896125296833490157620) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 7305649321597894688782) (lf 1892515) (lf 1892515))) (node (node (lf 9731956875) (lf 900809545872900120) (lf 9731956875) (lf 9731956875)) (node (lf 95119232770189) (lf 7896071238244798824472) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 747682760227078164) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315497005) (lf 8707836062781040951318) (lf 7315497005) (lf 7315497005))) (node (node (lf 810733704834072708) (lf 819749701120606252) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740197) (lf 6641584558137745408030) (lf 101716973740197) (lf 101716973740197)) (node (lf 13624729743) (lf 107762542051396) (lf 13624729743) (lf 13624729743)) (node (lf 25502253116) (lf 130857453863016) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 972885277557784644) (lf 11074117765)) (node (lf 990895282651873420) (lf 6198817656675055681552) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495992488) (lf 7084360466799689891884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311374549144) (lf 1153030365385375752) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 7046766631) (lf 7895909108658213191704) (lf 7046766631) (lf 7046766631)) (node (lf 140750441922748) (lf 8265060184905422045248) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 129752305074196) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 774704902311346204) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449468943) (lf 7895918118056491204636) (lf 7449468943) (lf 7449468943)) (node (lf 119310502125705) (lf 972862741730230294) (lf 119310502125705) (lf 119310502125705)) (node (lf 1958063) (lf 17181212708) (lf 1958063) (lf 1958063))) (node (node (lf 118208171548823) (lf 900815593925050414) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 6715398556030482104350) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223377) (lf 118757658394704) (lf 6510223377) (lf 6510223377)) (node (lf 3318163) (lf 1098969579549671460) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 1044943972181082182) (lf 4765048839)) (node (lf 417827) (lf 7527028265980833103888) (lf 417827) (lf 417827)) (node (lf 1564851) (lf 7896125292435443646508) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 78074720927756) (lf 15101304989) (lf 15101304989))) (node (node (lf 95117487743115) (lf 756694357259911184) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402149) (lf 7084306412609045069848) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 1062934733338279944) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 1099005862360186900) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731932296) (lf 963856087936163868) (lf 9731932296) (lf 9731932296)) (node (lf 385069) (lf 7527046286976412385308) (lf 385069) (lf 385069)) (node (lf 15772262603) (lf 15973179502) (lf 15772262603) (lf 15772262603)) (node (lf 16577880243) (lf 16376070200) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 1008913530995081268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 7379562407478526738462) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 630578719991365640) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162383) (lf 1153030367264423972) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 140748629082150) (lf 1335429)) (node (lf 101715094462601) (lf 1008918477656555596) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 7895990182247599030312) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004270018969750) (lf 16375676936) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 1071986461069115472) (lf 79791760605869320014209028)) (node (lf 8412526040113757855906) (lf 7379508356586416799760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559197) (lf 8265105211006091182126) (lf 12953559197) (lf 12953559197)) (node (lf 827427) (lf 6051198666989325418510) (lf 827427) (lf 827427))) (node (node (lf 7527046286980976582788) (lf 734172511369134104) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 15771984011) (lf 6715425574329711493144) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 747682759824424974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 6789140491931134230550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3556941829) (lf 774711505823563816) (lf 3556941829) (lf 3556941829)) (node (lf 12282405043) (lf 7379562406379015110684) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 1062940781927301158) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986815033) (lf 15838576720) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630585349) (lf 3522869) (lf 1099005864776106040) (lf 4630585349)) (node (lf 1302683) (lf 8264825971336519286800) (lf 1302683) (lf 1302683)) (node (lf 4362543129) (lf 8265042157312772997160) (lf 4362543129) (lf 4362543129)) (node (lf 729161) (lf 7305793433487435923464) (lf 729161) (lf 729161))) (node (node (lf 110512261243017) (lf 3457393) (lf 140753864818792) (lf 110512261243017)) (node (lf 6715398561535624495238) (lf 7896125277042280857616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 7527136373262611120182) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 828740402130911246) (lf 1990851) (lf 1990851))) (node (node (lf 96217938927759) (lf 918841536568459288) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 8265042148516679974936) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 85222083919892) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233612) (lf 1153049058022850582) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 47830836387863) (lf 900814488306475052) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573461) (lf 7527028273677414498334) (lf 134702322573461) (lf 134702322573461)) (node (lf 13557612686) (lf 1071964473856475204) (lf 13557612686) (lf 13557612686)) (node (lf 16577847487) (lf 130857722298476) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 134153572581444) (lf 13221798021)) (node (lf 10551960965571011592206) (lf 6715326490739862650896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845361676440) (lf 8264952087519248678956) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778315) (lf 1071931485487497224) (lf 778315) (lf 778315))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 3825541157) (lf 6420178589958019465240) (lf 3825541157) (lf 3825541157)) (node (lf 581699) (lf 8265105225299742343240) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 17181081620) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 878297595318222876) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971407) (lf 6641584557038233780252) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 12349300792) (lf 128106595131529) (lf 128106595131529)) (node (lf 909417) (lf 127554489745446) (lf 909417) (lf 909417))) (node (node (lf 100615985488019) (lf 918829986596020270) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796967) (lf 7895990176750040891422) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 16375832656) (lf 16309215443) (lf 16309215443)) (node (lf 3482023) (lf 7305739405685070168100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 140750776565830) (lf 13355786375)) (node (lf 1466531) (lf 6641602564839673528336) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 7084360467899201519662) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 8707538819708075819020) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835723) (lf 878296495001272336) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716168319113) (lf 8264898033328603856920) (lf 101716168319113) (lf 101716168319113)) (node (lf 918844288368394372) (lf 698140415009931276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1099009160895119380) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 10134659219) (lf 10134659219)) (node (lf 4362461201) (lf 6715398554930970476572) (lf 4362461201) (lf 4362461201)) (node (lf 15772246155) (lf 2097307) (lf 15772246155) (lf 15772246155)) (node (lf 134706416615604) (lf 13153992772) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48929945346069) (lf 1008913531129298998) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669479) (lf 7527172388865490616350) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 6789041405042750504968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490067) (lf 1098997067340775460) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 1153040263003439142) (lf 1335431)) (node (lf 119307280490633) (lf 1008923977362178134) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543159) (lf 7896017203845363302440) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 8707601867903835865096) (lf 5973401673) (lf 5973401673))) (node (node (lf 92919001325703) (lf 3490139) (lf 17181868112) (lf 92919001325703)) (node (lf 1368103) (lf 7084369458605781860368) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 9530114062) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 878288798956634136) (lf 25840603766799) (lf 25840603766799)) (node (lf 3020251149) (lf 7896017195049270280216) (lf 3020251149) (lf 3020251149)) (node (lf 57729259987013) (lf 85221681266702) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 747680006884605974) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 900812295390167080) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 7527172387765978988572) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629901) (lf 882806692436803640) (lf 130306960629901) (lf 130306960629901)) (node (lf 206716105719864) (lf 2097232) (lf 206716105719864) (lf 206716105719864)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 1108019661100728376) (lf 2483200005)) (node (lf 1279038238836817932) (lf 6420169578360718196752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 101717107974297) (lf 6641611587432091074604) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 8707745983091911983112) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379454317793297612932) (lf 3375481) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486322024707295297670) (lf 6198808653873847435288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564831) (lf 8265042165009354391606) (lf 1564831) (lf 1564831)) (node (lf 7047258181) (lf 675621313334919188) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480971) (lf 1008889885857701912) (lf 10671480971) (lf 10671480971)) (node (lf 1062944631225090188) (lf 6198817663272125448220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729796874249) (lf 134150821675028) (lf 57729796874249) (lf 57729796874249)) (node (lf 1067481769849749676) (lf 108862657576996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371463) (lf 918841537910636588) (lf 47830836371463) (lf 47830836371463)) (node (lf 101716973625493) (lf 6641602572536254922782) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 108862053679174) (lf 5436448841) (lf 5436448841)) (node (lf 16510730430) (lf 16376512622) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1153040265016705092) (lf 1543577607)) (node (lf 105014031999119) (lf 7895918111459421437968) (lf 105014031999119) (lf 105014031999119)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 8707836055084459556872) (lf 1810643) (lf 1810643))) (node (node (lf 42333143965709) (lf 684626310546522128) (lf 42333143965709) (lf 42333143965709)) (node (lf 57728185999397) (lf 7379409281792660979736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 698139315229851656) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1098979474080727060) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957261) (lf 819740898585133084) (lf 5435957261) (lf 5435957261)) (node (lf 1071961176664260774) (lf 7527028272577902870556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1044945627757707400) (lf 13288824902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 893009) (lf 17181229094) (lf 893009) (lf 893009))) (node (node (lf 118208171532423) (lf 1008913530592428078) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 7527082316872943042590) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973254165) (lf 1071975468972752984) (lf 5973254165) (lf 5973254165)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3342673) (lf 1153040265150922822) (lf 11208417415)) (node (lf 88255274414894044227608610) (lf 7527046280379342618640) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 9395896332) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293082253) (lf 819744752043212816) (lf 95118293082253) (lf 95118293082253)) (node (lf 828755251310133384) (lf 7084324427007554584600) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 828747552983023628) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 101165136543766) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 819744752982736926) (lf 14161207443) (lf 14161207443)) (node (lf 3020234769) (lf 7895990175650529263644) (lf 3020234769) (lf 3020234769)) (node (lf 42336231399437) (lf 891802896575283236) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 130855037943876) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 1008911876090257472) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418967) (lf 8265060166213724373022) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 675614716265152520) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3408153) (lf 1099005863433928740) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 7305793459875714990136) (lf 1597579)) (node (lf 972861642219094152) (lf 6346364587667236257808) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 7527091329569755938856) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288983) (lf 747672310303211528) (lf 6510288983) (lf 6510288983))) (node (node (lf 92918464454789) (lf 3440993) (lf 1099008065946878040) (lf 92918464454789)) (node (lf 88859811120682653817520134) (lf 8264961079325340647440) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 8265006135112823734324) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 17181032462) (lf 1876131) (lf 1876131))) (node (node (lf 9961448974183116652550) (lf 810731499300347928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7315234853) (lf 7896026202248525037592) (lf 7315234853) (lf 7315234853)) (node (lf 44535120453641) (lf 1071941932995690510) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 972859988790345750) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 6641530511650192507012) (lf 783720904101576748) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 8265060165114212745244) (lf 31339638464533) (lf 31339638464533)) (node (lf 1062970472097464460) (lf 1044936279022436408) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3113068) (lf 16376332376) (lf 3113068) (lf 3113068)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 8560181070686570725444) (lf 10000343173)) (node (lf 103914386137229) (lf 7379400270195359711248) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288703145) (lf 7527055302971760164908) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441666201) (lf 7969885227341442498568) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 22542605918217) (lf 6715317487938654404632) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197728441) (lf 7527172407557188288576) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 108861583835156) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222791) (lf 878288799225069596) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 6715326497336932417564) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 828747553654112278) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 129753378816036) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615582834835) (lf 1008900880973979692) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448785) (lf 1071965573368102982) (lf 5436448785) (lf 5436448785)) (node (lf 3187075) (lf 6789149506826970382372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3260743) (lf 1153051260133146692) (lf 2617368583)) (node (lf 104464276209806) (lf 6641584550441164013584) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564861) (lf 8265006130714777223212) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1099005861554880520) (lf 1728667) (lf 1728667))) (node (node (lf 80999653353768227677749252) (lf 702640711203520528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766601) (lf 6346436649659320827928) (lf 7046766601) (lf 7046766601)) (node (lf 5167980613) (lf 882790748243132424) (lf 5167980613) (lf 5167980613)) (node (lf 7986798663) (lf 140747421122580) (lf 7986798663) (lf 7986798663))) (node (node (lf 79724123619464) (lf 900827138327379996) (lf 79724123619464) (lf 79724123619464)) (node (lf 8781505959233624260750) (lf 6641602571436743295004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 14496784472) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 118759604551736) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 918841538447507508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 7379517371482252951582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922480205844) (lf 140753058881640) (lf 186922480205844) (lf 186922480205844)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338247) (lf 3473749) (lf 140753864540230) (lf 40133315338247)) (node (lf 99517413531813) (lf 6715398548333900709904) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 7379562416274619760686) (lf 4094074925) (lf 4094074925)) (node (lf 193520556769360) (lf 17181016076) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 112710479093893) (lf 918813493921341456) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936279962452104) (lf 8264916047727113371672) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 98531217821732469624815622) (lf 972862741059141644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 860233) (lf 118757322850326) (lf 860233) (lf 860233))) (node (node (lf 15944596496403) (lf 900806791725080606) (lf 15944596496403) (lf 15944596496403)) (node (lf 368657) (lf 7379508363183486566428) (lf 368657) (lf 368657)) (node (lf 59928551661581) (lf 1071946881670430756) (lf 59928551661581) (lf 59928551661581)) (node (lf 13798700558169410289718) (lf 13288210502) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428896601853558792) (lf 918844288233209928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 7084324435803647606824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 101164197019656) (lf 135804250415303) (lf 135804250415303)) (node (lf 3391773) (lf 140753864261668) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p41359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47de8638445033d0f561ea829ea3eb129c2604859825a05923dfc7bf10b213f28f9c6e309fb133c27e44ed89aa13b281bd0370f2642928f8c4d5008613d28f7c38f08e547b62328471066547ae02681a0a3d309ac37886b2a3cf206c3eb51e582ee17f42ea51e38a9e1c228f0c2e90de201b415951df80d2467a6f5c15702b237aa8eec0891027204c8edc8c50fb1209e45a882690e746fc43951d9899e13f48ebc08923ab216446187d6a3a70c141aa51d18bb2473e466887d917a21f28e6c747028616ba8e5c4d50a9a472602184f2a34f19cc3dd51a584e20cca2c7c6c90e5e163c2ca87310f5246948d38774a38f152c38451a788e2119419990f50772468c6b68d4f0f1e35828d1c6e50e151d8e3b1876c8f8f235441d458f8d921cbc2c791b10f5a1ea48d387310626468c1368463060a0ca42b287c691930984894827c8f9723243e5889d0cf5471623d84baa387233445dc7990f9b1f3445d47c78ae2166c33287bb0eea1db42608433073a431c88286a305621c2c322864b0bc6144428187c6a3831e7445c8e798f9623243cf44e3899a138a27cc4cf09f11f1e8de8e790f8e21563ac8f388f8f098435c8277102e1f1c42a87591ede39dc266803509c539e673c8f831e9e3cf47b98fab099e098c37080330d7e09f427c8811237f230c42c51bda37a3d3c15d8f3ca37b0b4c1638f30a363196c330859aa347163c3d686c90e5e1cc48d891a2a373000c07151b584c209e28d8c6c9065a11cc3b183ad0edd468e199848d22c61eea389c06b0165163e8d386c90e5e1cc48608101065e163c07785970662468c118876d0d461abc35880250e261c2c8d851af80d201bc2d747138f5a1ea48d791b5012e0bdc17d8443088a1c4c32087baa36b1a8c32f846f04621dd40d090c707821eec21a91b905f61c242a2863b236946ee5168a250372286a8dcc06b00de026c8dbc6110c8d46be03991ae8f43120c3d051b5846208bc0f08d6d1a4634e46a68cd91aae0f640f585f1163d46ce3728708a363356c3ac8d60a35f01ec2d751a78d921ea43d691a70cb61a143dd8775218e1db4351870b235335b46af878d1ac1469e3d686c90e621cbc8d3858f0b2e0cac19886850cc611cc3dd876109820eac3b751a78f5a1ea4364872f0e62469c35191610cca1eec3ba848d0982431c1dd870b235146b626686b70a52138a8d5c7e5102946a68d48f951f1a1e347c551a9a35646a47bd878d1ee546ae3ac8f98a3531d642eb8ec4a34f1b243b651a58d92162c2c891a38eda46863b08662a33f0c1406481429ccf399c0ab81491d2d399e73381511ced46760b781a0821f12dc3da410b8216002c08750d7895e435a8cdc7890f65466611484a1035a09428cbc487232b1ca43d25193914622944245191845e09728c7c7b9231b12ac3da44cb8bee06a6444880a8347068c00681a8899309a402086d107720bbc14940bb8996117c26440b98176002405c518b809a13ba3e1c7d90f83001c3e187c08ff322f43fc5189896a1eda8c3c6c509d9461613583ed05d60ad28c1c6b904f146062ff850ea2ff03241a58142a2fb1b0c385517b8de61d7c1f8878aa2f30e5c2395177871e10028bac01b03bd45ce0b781e2a2e31354134804f004945be365859109e9347e68f8662a2db1b4c02784f0a2d7226442a5169918a204a8b3c75f0f1545961ce8448903305c423947c98f922062066c2330199458e33291618aca166a8afc28100491f4e407867d0fa6229a8a7c01b03cd201e8a78806a2bb0d2c239515b856e1bc437a87b6a2b31bd415a515784d60ada8aac17503b9454e0b781dc9007199c40151518e8e05041ad514f91aa226a8a6c30506b5452e2d58f7ea29344c433e5147888a442a8a2c22f0282097a896c22d2259450e3a387b4a28309ac37b82b6a27f123c263513d891a13123f2c8b50fc944ae116912aa2771d7c3b651398cca166a417c7d3105d44de4628850a26b1bdc15a488591aa2212899c7ff113944c6866889ca25f221446a88c69117229444548898f9a2222896c6692257123c123512990aa226440b5127891a43f2860c6692181449618290f4a2470e1c1b88a82a243120c3d1511f8e2a1cc288ec82b117a233288dc30506ad44663738708a22f0c14396828306691c4e361876f0d461c22388c7110d2e1c4a88acf671f3e1e4c7d45113866611cc138838b074144463e888d0915f033c39090fc8f9f1f3c457510f890a43a2886d0cd2211442e24684c0a21312043d15107888a1302882c4412189440e236835ea20303fc12350ff84da09bc23950fd860a0ce23eac7d510620f7a87dc49921b543e687084baa1ef21143ffc8cb0ffd43d613f8491066543ce0bb825ca1e3136426d8662a1df1864876c5cd0bb943ae2e685f6a1d31c943d250e7871e4396182849108e508e61138238a1c70df41c38a74a1c3433442250df8926066412250dd848e090c24981a4a1b70e341ef50d9887a088a86bc22f038a097286ac6cf09e5434e408881b9186206a425c7d3109543460b78024a19f08bc12f50cd91962322865c84321932354403480d914a2032863c43f218b122c26050c389220cd2860c22d0206200e24a82468fa31f4440150bf8d521a84117825d038e07143c54245845a091285ec22708f608e285dc2290cde127412850b9815e089285bc56b0b59) (q (ReplayFast.packedGroup 6 0x22943fd47df90821f7a3e2c8990f89218644c88608fdb22643f6486f916221ba434c8b110d1219e45e8866905722f441547ef91961fba3dec8cb0f7921ae465886a907f235441f483191aa20c23f1c8c50fc5001e46180068d2b22a434a465591261952447c8950ca920fe4478654907b225c32a47ef9122195222ec83f08b91ef641e845c82db1fbc0b640078f7a001a3e2c7c5000d4936364924ca5df1aa4398525980c24962976c6670d0948d610d9234a4c7019c931440789ae101a1fdc52307f50ade13582b6a45309a491442798d7a09e28f2c4db23c947ce03391f2a31713548c552eb894e442a8b7c4d522dd461e26a9186a2ff01cc8bf4803845a200a0bdc23102f50c461368310856709ac15942b184d60ac2120c22d0481090e1168242849308b4124429584d20a52149c26905250a3e134828e852309a414842af84d60aba277c4d509dd13d626a84f48a1f135c287439b84de0e6a2eac4db0ba90a36134828c84b708bc12d4259845e0962974c4890f4513c626a84f087fb01dc1fe52b78de64ada8c2c0772309466e258919aa28301ec8a0516d89aa45b2750c06100ce3a82973c46d08d21002972c1bd00494b8e0918024a5c30ba489a517b8c0e45ea19ec3af08e50cde19b846306794b7e32c85b0a5bb0cc4239527d8a8e135c2ff8406a3c319642d750e78d9649f21a8c4ad21cd0ad6174806d04d64784378834d06a20ad296dc39d03494b6603682e922e520864208820856b0ad496bc3e508e54b562b2859ea2b31c5485b47f382d61fca1fec26b07fa4562969c65d0c214b4613583ef0dea0ac2967c5650b591cd63348734a2e709ac8b9487b919621ea14fc263053d4b360a38088a41b01dc13583fd24194b2e364913aa5931b5c27e513584d644d2963c02b03f2022a962c1390049493e131924ea26b0fb489a52c38db2497a063c0c70cc54b060a98088a2e71bd48b952bf8e2a1cba95ec74723114aee33292b4a563085495852b9a3ce021291dc07924754ade26b80790c0e143a95ac5650cc51f9e46187e6a517084c94552b3842e4ac601f80b6a4c31b1493044f389aa012427952af817a047a41dc8d510761172938c6e924e14ab624883c8a4bf098c162925ea52b17a494a52ab8d821c5439952a98d1a13f2953c7df1082218c27dc4cf09f54a5626782c90dc64a54952c3d324c54a8e01f80b2a54312ac863529f8f160f3492dc06724b6498a94ec26b22694a6e10480b6a4b7496c41052998d86468a8b3c6e722cd4a5e26a84f2a52b494c27f5293823e1fac42e52918d862146373870a87ab2144462806707a94926371806724914a3e25283ff08c21302939c6eb05da153c93947f191861fc2946c65d0c1149f626a804924f94a2e301928987e207821d9c3bb089d0ea61d983a908e5497692e808aa50f15942d8408d84c60232942c6c50e15097612e9216a4771ba426b854524754a0e35286a700494a0626783d9248a498c929d25310c149fe26b86c10092150493ec59509e149ee2c9858d0cc549c63629270a303135c37385452301496636d84fc87f7016c92c43f587ea0fec23952798d1a476293bc26b056949d6374854124e71b1438743d590b647ca047c01b0219023637083d480030234000808ea4e31504384517387de0ad2105c20b22e5498626a9260a4df1b8c8ec524ba4961cba936c13302c949ae3ff8808a4d316ac0b251dba3b62142933c23f034d499613186e107b20a7a930c04d24c1498e13186e3053d46163759184a4c3152c279525f86860a7292ec7df24b7210443191f2a4b3133c36f85e709fd495e25b9190a493492441052558f161bb48c752539132207a928c5fd0cc5493e1a2829ca49b1cc4925c6a90ed94926420886309f9472626b854323911fce26680650a2e17c492287f30375491e32585030c894356093816290bf135486a406387b2018a3f9c7f310bd491636f85f109fd490e04587dd91321f72920c21100d602da203c6f300de143a202c40508ce101a91fc03d02b6485291ec6c30e1d018e1318062916b12ac88247eb916a1faa91dc6010a1d48e6006800903b948de00481de9157098c164829d23ce022a031c6d900c60a7a3f9c8ab0fe548d617a83cb8aa202e21e3c3cb08c20f1a919c5030c1144d603d9134a28712d48a1523189621eca0f2c1e51d7a07e47af41e583ee07f476141e183ca00540f042d785ae48c479e82d51ec148c616c82e11e650b5e7048dff05ae37ea917c269008e0a32916c431085a2c423bac5650b5d1dc63b88ec31ebe07b477f47718ee23af40fa8eb48ee307ec0f78ef68e731dd434d87708e6b006c07690dc8d331ce434c8734a457233c411c8b11045032e2d985ad0196050a914c6d30529489e061810484bf119422f825ea44b04dc01252238e7616b215bc4af09660ada910cad515a21034569521f895a0ffa90ec6b100490c8e0b781de84f30984019832304f1486e11784a9218e097490cc16f0349485e0618142a42b030c08452138ebe1dca3e3c45d0f8e231a879c22f21e6198a908c4d50d96165427a520f84d6483637a82b6a41719943425209894e4532903c685240b19642d6520389aa199427a4835917a20d2900c4d50d9e13d28a2c4b3228947fe1f8860a848f08b412351fd8186041a8fdc233045a041a8fcc26d060e00928ecc05b23b1) (ReplayFast.packedGroup 6 0x12c42394ead8ffe42f2755c7a91e893aa636584f49d4f0f9c0f14ea38fe6144415c930f0aa2152438282f51d463efc7e087911f923f6c7e54ea39d1e3a8c7548ea70f223aac756875f253d3a3e02f8e8f25f63f72747d3111f9e1e447478fe71fb71ea42d94f118c6e187c5164e8f80be4bec7f24cb5a37e47ca5f8c81f10c247cc3c787531fca3f849658fe297bf19942cc48c58f1e3fc47f987a90e9a3fb23f9c8c500da1fcc98782ed017202dc01e8162965b00d498b48c59d263cc45f887f3118a3a3c77991f310c620843718061165a096c5ef83cd19692cb6596925f037232d61a182a097e33c449958f3697bf2f7c5f881ad19692f7e0d881af17bd3c4674988c51d1e3f6c78887f325e246f492d52f19fb63a3c15c9312a4bf096c56b525ba4b64c94574cae9185a06bc5d6525b95d230b40d88c1c9fb701bc9828f3d0e9e3d027ecc34305393f0e36284f09d1f1fcc3238e8e9e271b148e54f0f8db21b8c7ef4eb98dce1c3a747cf39260201bc46a931a8fe73a4c3f98fdb1f863ae401e88c5261e3a9410d92811e6e3a3c7998f310586496a747c21b1d1e3cda786c48f04893b4625482588fe71fcc7ed8fc3118a4c74752c0a90e213a861618f329d1f018478792f11e191fce74788c51f863f6c036931d01523ae475092d9042a09ac01e81e90b664c0c3789277079a0f9421d8ef302f64bcc79b93391da23fa47f887f31fb13a867998ef31e6e3cec2f48c2d05ba3cf2747ceb9007a4c2410a8ea11d1e3aa42eb92f71d493a867ed8fc3118a3ce498e80a91d42497a788cf111e193a867988f111e263fa41638ea09e2717a48de8c2c9e23017c7888f13058e4bea98ecf3911964cdc99a85c7199d4c267ed8fc3118a4cca92dc3d324b53f6e037840711aa3f6c10d93091e654bfe1c8817a9fb701bc46a840726393f0e79c8fc31fb54a06176806d016943ee13580249f873f0c75c803d0eea13ba7e9c39502f53f0e75c803d263d3c567e18fd3058e3efa75cce711e724cc475c92ff118a086c7ed8f151e6a15ec79c92ff23c245840b18aa89fab1a342714f1580de101c46a90dd080a3c547998f3d1faa3cc27edcfdb1e6e144c79a4fdb80de235479a85291e793ae679c8eb926623f6c99d4eb9a6623ae479c92ff1fb6058c87d4eb9a662101c75c4fd587a60b2c60e80a915313c567898f0f0f1e3c5275cceb9042a3f5275ccf3b1d72175c79a4fdba50201bc46a8fdb1fb214a47f4533b9e724bfc99588c502c64cda99cc5e9185a0e0c660533795564cd679b8f3b0bd23bca998d32d26614cce7988f3326660f4c7795333a6660b2c79e5333a4b63cda998c04323c24a5c277932f8d964b52996c043263f01bc98f532b80de2352994c043264f1b1494b5325895e0962990c56901994c566bb8662a55315ec2714fd7a552138a462c8c51fad4c1e360870c9f9b01ac8c148c5a62a01ac46288d51f9a00f49838f38a62b01ac46288d51f9a010c0068f39250208448c148c5918a3f5e0358fcd001a460a462cfd71e723f340068043007a2314983c211013a43ec97fce93029639c287dcaab11962ab430a8f3a9faf3f34006806b23064adc10782111fab4c1c7ea48c580d63f6c7eb92b721ba460c10782111fa223147f44fd7a62a3f7c2948fd69fb714cc2938fda9f9b4bfc035932100d643ec46a92ff1e720ae417682f51f7e3a8c7e7805f25f6144c7e686c50eea13c2991c05f06861b6414e53058dde143a87dd30521f54c7e2878697252d43ee97f806b263e4c8479c90fb05723ccc1749312a64302dc1078f32a63f4adc98ecf3d1e761e347a2531b9e7a14cc79d4ff58eb21d447fa4fd59fa23f543c68fd2a633494c93153178af646b298ac51d0a263f6a97fc06b25fe490498388d50b661b9438686c31e854bfe03582b925fe4c3c17688d526253a867508ea925f63f02989ce931e6e3cc4988c06125f54b0e96191f2a61f4c2c79c530d8d9613c2985c7591e794c2679e878f1e894c1e79d87931e794bfe97f93058422191a981c65d0b5d4bfe205806b1e724bfc46a93019e76146c79b52ff85f2437487d52fd81ca009297dd1f30dc60d0c96152f9a19a443a8adc16f22b60c8a97bd2970d9e3aaa97ac667048543ee87d8fdd0a3a3fa2979c4d5004a03a427752f1a3e61b8c1a182c32587218c410829c9f870b741618fc2a54b4b7c34252958de20aca940d2811fba144c7ec52818a4e146c7eb48c59f820b2c462525f8eb23f7a922c3cd03c1471e25b90ce918b3aa47f48fc11fe2017c462808ca307077c8adc1e3095e433a462c6d900be207c43088c51fba147427e51018d821c2287dc5330a363f7a86ec6f70a1d2356374850e9197478434248c5a56e1e3c7f848ab80b222aa461c22d21b922f603392948b1f1c542c748b184d6456a454c0552585229602c925e9147019c9404899899e491244bc06725492256130918291271b148e3424d84520932129c22904a52246334910084ef098413b427d84c209f213ac26104e909ee130827a8477089c11d423d844e08f211bc227046d213620690fa84ab08a412a425184520942127c229049d0a8613182a08537098c14d44ff899e13fa14ec2630539140626785009073213441c480f909a203a402c84d100920f6452883c82db22940b64881914a228a438c8a51101210645288708ff7))) (q (ReplayFast.packedGroup 6 0x122c2625483a3864ba2a40c7b90d1151e60679478a8ff01dc157511da23a0e82a3ec6670d1151ee2c2864f0ced51e60be8240a8ef118c22f846105460d5c3d48400a8eb0e3420883a0a8e7123c26254718c5619daa37c0f9225921c63198798905b05f42ee4653874620a4416883b10e2194c2ee546d8c561772a35c5650b31116e22d8315074151a61528024a8cf18643cc54658b9a18642fb546390fa1772a25c56d28955186155921ea8bf1c54364872e9fb712947ed545d916e1e6aa2dc13306a9516621c84c0a8af09fc1c883c0a8ab125407b82410322065c04880a923f2507aa26c0f32899514e18281330e8e12d41ad545184fe0f02a27c6eb0e1151360738024a897049c066544984fe0bdaa23c38f078951163659296905f20bc44151a586024692a21c2a907fd51063cc93df0f4550fe9ee8580a87b03ec0b3543b8e021e6aa1cc6671006091402280eb03220092a1bc2190d0d50d61c69418a8670a5c1ee541989065062a18c4a10ce206e43be825507be20d4405542f856245043a085b2a85b1bc4158542b8cce0912a11c495284550a64028882a84f212c4605425a19a1e8aa11c66727a5507e07b941ea843231c890541f84820ce4199819728355076199941b8d9a0a4aa0cc3a3105623343d1541783320f12a0ac48d27e5504e07b8240a82318f4343540f8c7a1a12a06c69b2791502e46888810ced50261dd8738a7d312cc9f454078c3e19faa02c1850471500e1c69401890644840c2911d07454ffe8669120a7fb0f249fdc46d06694fe6260846906694fde25587b9098d4fd643e85d8a7e7129c26353f1894e0d6a9f7c6671e194fb61c6883aa7d711fc06e823d831a08f29f4c12f219d4f9e22280baa7cb1ee49f1c4ab227d4f8637582b0a7bf1f3446641ffa7a207fa9eec84111a14f6e88493d9919a4f5e3e6879ca7ab233c4378584a7a703dc12353d18ffe1fda9e7c333279b0c2439753cb8d921dbc9e4c6a90e5d4f1e25293c5886643129e1c04b05194f061518354a77f1b1c14753bd8cce44aa9ddc667048d4ee602c85230dc6022c8ea84fea76f1afc99b53b584120c8a9d9c6c700820a42995c54926554ec602a814d01094ebe0fb933510260002868c07121a14eb60ac8000a7571b8c14e53a9a66e054c8ee53a78d1a0a729d2c7dd00014e8e0b8839a9fc701cc7f153a182a600029cfc6c70e154e760b38a66a737011c0b34fdd80e63f729ccc04524ce069c87f92fca72f06cc3e05395808e0a429c9c39f04e94e4640f85110fba02229aec04b26b93fc635f8ff0a71f0024149538d82ca042a933c04524cd4e2e369804f25e54e2603b83ed24ed4e1e02586d1077e0a4a9c2c8870be54e0e2c99381809213ba9bfc53f09dd4df635c9336a6f71b4c02784f4a6f3129488253778e360c429bac1730ba94b36014805525994dce1719134a6e31b4c0279296a6df17ec331536d8ae2138a9b5c1fd00014da635f84e3236a15c41899214a6cf013c97b5365809a217a447c58510de223a9b1c571230d4d862a09296a5ef0b9c97b524f8b4e198a36ec6dd249d4d7e18e80e2a6bb0bc4363935b876e0a4a9acc6c30e114d5e2b893558d7e138a954c6bf25514d4e36d802902aa47622b3c5670e3d4d461c78402a69f0124993534d8d8a152c387534b8dd24d262a2870ea68f1bac387534580ee4bda9a1c3eb08994d062a084f0a67f1bdc159533da3aa021a99dc0070fc31f8407153398af630aa99bc033063a46d299ac03926670e7c13d52418aa201041799240a6631b44149531f871e12b4201531d8dd21c3a98dc0fb0b394c5e0e0817aa62701ac10780b6a61f0bcc020806d25ed4c2e3638290a6131b148e4530180820cda97bc6eb0d8e4bce93b82b305260d4414852f18da60a4a971caab145206bc52952db891a13042348338a53f1b4c148525f808613ba92dc04105194916037854901693086205840507a630828b3c199092619a41224ff180764b6c13d4fed8db20b3414e45a38f7612f43db459d8b3a19642d14fe78dc6019c1a292c29fcb1bdc09982b29fc70d4c7f0c6f122ad3f7e0b792e306453f761a992949fb710ec260471986561c644624fcf894a130a7a0c67b1e6f1fbc44e4eab80c249641a392929d430e3c1e047f38dea0aca3a6c30d0d6504860908f390e9a0ba498586eb22fa3d0a3a6cea11e7213dc3f98f330e9a154479d87911d551d367998f3d0f1e1d3279ac6610b5d3c3e27b85b29d471a843974e938e36231606283108ae715cc3f748738956131a150c4a9098d04867498f311e72054475088730fe61444462806123e6218c41086e306860a841e6885d0fd6048477983d91fc123163f985111d424c441638f3c824323140904ea18fe63f749874bf18952433a462c24b248a0a82439cf311e7205443f98ea30a22231410d821517e215242a78f371e7621cc79a4e8f8dca3f225f8c8c504363d0479d48c58fe63a8c28888c50aa215247508e8e918b017c2888f1525f63c5402f8f3902a202ac2888fdb118a151c7878fcf1fbe2fc47ec4ed38cd23c32439cf390c5621cc2bc85b30bae468c3608ed29d573aac7a34fe19e8a459c7a14fdd8a923cda7e8c579235923167f488c51fa13d0679e8f390f1a1d367a28f470f521d347a04fdb8c3229a2755ceab0b6521ce8f988730b913f26360870a9f7f) (q (ReplayFast.packedGroup 6 0x45c402586c7050a0bc42d08d3729ee15fc6cb8d851a5607dc02c80850fae206c04692131b6553e6116818d16cd53de1168b6718960634625846b08de34a43b784110ebe100462a4d378cb619842d0822d2a0e312c5b3818d1a6d53ce27190fba3b602226c7d2fb1b1e340a413cd0304f21194238833921f653cc4138d8f8d8e468a413c6e505660cfc93b82db0816054c190846508de363c3ed9299104e0f0c1c4842317f953ce17392fb8eae3ce287dd0fb05ce0bac6b950fb9a061b940a98321273e3f7403e846508e20ce4330865b0b3e058479c857d14ed20968b488249bc305640a98cfc9bb70fb491c4dad846208bc0f481f703d635cc69d83ed03b9363e0a980270cc2196c32f8d8f01124e8402d805703fa4c5469d923b1af1363e0a98ce7004e198432d865f0a22363c042805b00ae4c5469d90dd039a167c79c857d15f5363e0fb81fd03e234946bc8d3b009a48ec6ba85191aed35f60268d249a3f19bca6b4d1d830e2bea681c74b1acd26c637582b291df14dc6d3427988ca11c419c8231046609e4477826922e2543401289b11a060c843a58d049a07196c33085a108e208b42358d031bc234741ab8d8f068a274406e894e9a3b0b9c3a78dda9363359423284710672196c3308233046223bc8b885a12a1209a4012827104f211aca7b835721f6347a477c27908ca11c419c823108d608cca828ce72a1223bc1ab826b004a1354a8384d51a0653ec6d648ef99ce54241188233045e268468f90fb1bc235f41a283470066363c68e826b028600940a286a511de0acc6ed82b9136143ee4d095090cc208c4119857d1b9a16b41a284d721f6362268fc9a1046208cc6818d05068a33d4135802509aa541a673cce729e6340a673c31d064235f2278c4f1068e0d0c6c844f18cc2196c32f8d0f068a347a13cc46508e20ce4330823108d6196c11994f919ce09e41aa84f12a0609a48b8950d004a168426b951119ea33ac67c8cfb00be4bec28b85191a020bcc66955118642545c4d0550388d61194238833929f209e41aa8ce70cc208c432d82332a220c84a8189a1004a13542d09517aa1215fca8acd850686344aa88ccf519d633cc1a1831f1341540e673832108ca11c419c8ce704f253e4278898f0d3e198432d859f0b5e5424a81950689e353e4330865b2a22167c278551389ae16baa86c23104665432a88c2b92a2109e6673846508e20ce4a7c86610cb6167c13c82b909e2544667a82bb058e33cc9858d0089e308c411983212a12541c2be91711b120aec79c42798b5608c4119951106425424a83857d09aa45c46c48db7004a3ce437180670d3e09e427888110f7f14443df55118eae33f2a87d1e70111543614882690d3a0092a85c49d097554261188233136626dc0125507aa0e15f42bc8cf8aa0f33f42bf8da6a9fb36f42a78dcb9b960aec1688cdc9b9735c41628cda9b7b36f416982c71ae136f66bd82bb1b19339e2328471067253e411882331a06363c6e5802504d21a7c6be831d0576263ca7e8dad2a0636f43718d0304d235f418e898f045a2514019869f2a0a26cc27880d70a2223ac8ec80ad19cd5416330865b0b3d540e330865b29fe167c27854ff8a86150417d54fd88ca11c419c82691afa340c18e86610cb613742d094fb1365372e2328471067253e468186610cb613542d08dad1b9653f46be4dcb9b1e135c6de86e309aa36b401a869d05220ae46e58ddb05e6339c0a9851923b1372e3ac8dcaa9f31984118865b046609ac01284d509ae1a742d094f91a0636b46de803529fe35f414882b905ca0b9c6738ddb02a614c4a80c6d723b153fe26a8dad29fb0c744db94fb8af6372a4d8c4d51b5a1afc18e803509ae36f44c882ed19ce1464a7d48ef91de135c6de84d51b5a145c16988951362264440b80ad0fba339c02d8088a9f3196c33084d50b4253dc32d866109aa168418f89b729f233e42bc8cfca9f31354a7c54fb80b64ea2a7bc69d09aa53dc19089b729f315fc2be8da6a9ef33cc14882e70eaa3402a7ac74f1a09268611882331342267c01254f3863e33caa78c1af049d4e2e37b807b271553be06e823aa9db20d442354eb84da09ac1aa54e983a2075c01254e78c96183aa62c3bf2989539626a84d90b311de63bc8798a9c712bc0ec9190a9c31a8c34b8772a9bf12bc0e28258a9bb071c8c854db895e075412c54d981fe0922a6bc25329ab201c33d52d3a5a616d2a69c48501aa08eaa68d0491c9614648334e2b8a2614ac71554cf8222058aa49c431292553360498164a9974dbc2d754c98b9a186c2ee5195a7aa4652a63c0a902cd53163688294a9870a9417b54c1887a0aa417b54bf8a1a16d21aec74706b30d742348358a91b124ca4654bda816465aa5dc2a3080952563c49494a5cf4b9c1ab54b98d8e0a52a5bc4230f3152d625a87b4a9674f7ca3354b1a19a4ba2a57c66721bd52b607c8242a957231c466883b1056116aa4dc4ab0f72526aa18c38d286152a637a82b0a94f033c12054a59fc60592a51c5d102f552862539106a93f14343ba549d8cae1832a1bc667091e091425587b9286e1312a4dc48b08821312a4cc073055d525ea3188cca92b073420154938e021e72a48c47f04e6109c1d2548f8ada0332a46c1990481522e2539104a91312149f5880511a64652a43c7650ba94e8e3b393a2a90b) (ReplayFast.packedGroup 6 0x1b746e08d8723ae0b9c6968b5701a2060a6edc2db1bc254b438689fb0cc208c432d823300b601646c38d7722e20b9c2cd939c9b3f0c741898de12a5a1c344fd8d9f00b6016402b8d871aee350c173950d230a012c6cc8d2d05b607dc0004d9f805237841bc808893f71984118822d0cb608cc1178d0119ca37246dd80291bc2147c267805b2aa654e418e8d7b04d245c42cd8557172e27ec4ff80d1004a012c69981830fb2022404382c505b607a40f58d8d1bb6367a0c1c1830f8154e66808ce51b9236ec6f095530a3e1984118822d0cb608cca9c8d7b04d245c42cd8557172e31844ff802500960a24699818d194154e602d851f005254e2aa9c05b0a3e00a411882330af636ac8b88d7b2a730b44a62d27927511c36a96870d1ac13ae629595572a71378e1758e8e99af335c6d4852b1b8d335e29785351b4d1c36330865b19ae166c00186c10e1a1bdc23884650e160b9c199869899d304cc5324ce39d72183266bc0030e1a150436086f70e111c366f194c50dd2135c33082310cb608cc674955304d245c4012859b19be012c3868cd70a8a338aaa9c003298a33a438a86c10cc211c4232865b066649c4a99c59b0e6533a66f18ce10ea233a2671c5d719c5378e00194c50d8208c41198de305720b1416d8dcb1b0645c49ae934b2a3f361469385d71b15378e6f094c500061b0426b866108e208c4232865b0466378c67a80592a66554c2cd954b01121f5c40d86dd2a3e3412aadc08923ce1b72a99cde319fa14acaa98cf89bc7378c26b94c50dd2554c288866108e211ac32d8233045e166c38683572a6616c2aacc7511b4d55566c4852b1b094ae602c92b90db91c3600186c108e208c423282330e2a1ccc3868333050209a40124de39bc2531400186c109ae1984238823108ca196c11995530b36378ca8fc7150e660ccc134802505023a3a6f1c0290dd2135c11882332aaa09a4012804b2a3e016404487d710361b746d78d350bae378c6eb854526b1555601495551b1236146b893b72aaf44a495455558052016404487d90fae45a440d86dd1afe4edc6d75553a98a1ba400185412201547e6c487511b215316a968471046211941198d0119ca37246c68153058a1d446ee94c51b5645c41998d7b05f60c74a8f8a5aa98b1d446ee8059058a054c014857b0a5602243ec87d7226e206c271868d114a5312aa8c15d14b9553e118822d00960edc10c819eaa9b0b6c6cf4ddb9bb63522755ccf51b22361c7558d0eaa9700a40178cf8aa831bacaa05547aa8e0dc4aa4c36714e5551e536837d1501551636d91d8aa870b4416d8d72aa830bac385553f8cc216d2a9ec6a10e1146ae8d580e2aa7700b40148cf2aa730b449db54c58b56346a8ebc04b29890fee02d91d707f554de173870aaa6b1444a9a8519236636eaa9ac511236636aa477d5350a6223baa9acce10a52337aa99c167028554c68eb951aaa5f1d6467e552d8eb2356aa95c7592a4d54a6a828d40aa4f1d3c6e6552587721ce2a91c08900b6355aa90c6610b593aae05f81491d55547e2d58160a6fb0b4c9be551d9b861ea46e2551b80b613faa8cc231045a012c0d055178e2a47a2a88cdc325963702a83c231045a068299ed33d11315416118822f0c02077aa81c2890665487611882330d5e4872a7cc05b05aa53e2a7dc2c929f307f40455283846208cc94154f78dca16b29b1c66125f71b94698c6e90b593476931881f10c21402681c6c50a964d1a464c51129f223242714cff82ae15ec53b400380063592413c05703d6021213cc465045a11bc5b38c03031a347462584430781000e13c846508e20ce4330865b1a06000c67f832125f6209c02185a11a62028405393631b4e541c0ab8a769a3b34745b35363864215fc53b8385180534c632d8043007e19842d08cff06424d8c2bf8c6129ee34c42938d2ea9ef175c6af53638086354a413c46508e20ce413c8d030006209c67f5337817e052407148278642119423883390cc2196c2cf8ce10afa055c41352fb88ca11c419c82791a06000c66c8cff0086354c32d86610086168401f83210afe34dc7e8c7571a5d34de0208d8f180634dc050855114ee36f40a481571fba345a6c7c09f14ee055c6ad4d379a6e01041168b67180636f47ee8d1d013a399c53b4d37808200fc6c786e51a6e48f26c7c22d16ce119423783c9031a312a69bc22d16ce00fc020846508de028c17a8afb078206146254cff804e1984232865b08de334c0218041007e168467c8ce719e634dc68086e51a0e541c67f8551247a028c17a8afb19ee0f042148c4a99ff33b467c85d719fd34de1698895102e45ac7e88cfc8007000c678417f8a6e16ac6dd40038cc2196c2cf800302a60c8403e846508e20ce40bf882782ce29da0bfc57d0eaa3722001cd0304f2009c41386bd05a2363c001805b2752147c6e740038cc2196c2cf8d8f05a21af499b88170fba20543f2881104c2054c190807d004e11942388339000602140bf81610b5637020bfc027045a29dc51a88ed0afa541c069804d000e05fc697400380060154071857d1a6d363e16886bd266e20543f281530642009c6c780e300064ea428886c32365363e16886bd004e15f4a8393630a2215049d4805b1b6d34de68b85ab1b6d209e0a9832104f2009c232847106721984118865b0466209c6c782b925f6)))) (q (q (ReplayFast.packedGroup 6 0x1fb24d6c0d111d6356c5968d9f13592cb63f689ad9a9a0d146b347ed8b561d646dd40d188ca11c44cd83331ab6000c4d680d109e21fb44e689fb26fa205c8b58cf3165a5452679c6cb223d27ee68d83431b1927366b883431a191fb633092ab236249c42d740d19ab626b40ab846b08e20d54475846513360ccc11689fb133e252c18e80dd01a235dc6b88d0d139a017c8d8811f0fda207c9388d711b7a4c8c6bd49fb9ab626b40ab846b08e20d54475846513360ccc04680030cc208c432d82331b32166c67989fb004a37846de8fd5063a35d42948d7a9fab29b404f8bfa9bc319846964d99846208cc26a8043004933ce6ad89ad02ae11ac238835511d611944cd8333011a000c3308231045a196c119859b13f600946798dbd1a5b4aac2d84cf39b42376c04f8c0c935b11c4475846513360ccc6ad808d00061984118865b046633ec26b85b1135a0094021859b1b3126b66ad846b08e20d5467a8ceb02a20d0c0b188f091d734b427b846508e2266c1998d5b011a000c330865b19e654846cf89ad0b3623ac28e85131b5523ae6de8157045a23ac6d08ddb013e4ce46a94ddb955228fc06e8a749b43029c0508a3314ce037452d48eb9b7a055c118823311d600924d6cdbd02ae08c41198043004a3684475c9ad1a960c7438680ad11d526b64d68dad863a352a6d0c5112889367e001846508e2266c199808d0d824d8c95591e3236133ce27b866119ea33cc15d8d9f23621d64680854f030616b26cfc2310466367c67c86cb0086009435687329b3f144c7f38d051b334aac6cac7591a0134b6232847113360ccc00186610cb6135434e86ab2a65337e18e8d749337356c119823122e2198432d859b04d20234020802513f633c4119823104d2010401291711aa6055c2bd8513120627fc056899b1a9a0b1c1618d611a9e15449ae8d5f0bae348a4fdc4d71aad26ee134804100492646238846b046608bc0a185ab06ad1c361188233131e2644012468f89ee5482046c08d19c21c346db805b19be378467e952d13f619842d685af0d1e35f46c48fdd1a5a0ae4a628f388d1f1c34a9689fb000614440c1408d800654b438689fb0d821984238823108ca08cc04685710d1e378466f85ad0b5e4aac19991712a6a34b44dd857b1b46360e6c28d7d858a49ba4ddccfb19ea1b8c4dd4cdf846208cca9d91712a9526ee02d91d909fa0b1416882db10c633d46798cf70fbe4d748c2808719da07ac677468f811a15c4a96870d13f6000c3308471046211941198cd30af6337c8b883330d1d0236001952d0e1a27ec36086610462196c119808d1376336c8b8859b257e5482696c2e71fb9349e22182f693771c3433085ad08ca11c41388333000654b438689fb11331b0488f41838d8246ca046c0032a5a1c344fd86c1011a144428f8183236636fa0c1c661244502366f080032a5a1c344fd86c1011a33ec0c182b9058a34fc67a418380b608c4119818319e645c4aa58cf904f302243ec913724f2138a0c1c05b00061b04238846504e200b419980890fb21f5c89b91bf26aa33e43a88d0525564e748f98cf4811b54b438689fb0006198423884650cb600a4046827105a23ae419981830b36368c95593531b5d060e0c1808d05a2119423882710666378438689bb2a12013413c88991a5926ee26a846508e209c41998de1046208cc4dd802502ce23aa4ddc46508e209c419982d100523784386822d009a139c5b288991a5a061c0c68001102609d244cc2d10052016ca62408d830600a46f0952d0e1a27ec001866108e208c4232865b0cbe08cc0468333262a016c69382b905b6372caa1889904d646148b988631a7618446c087df0be2021c4dd8c671b5a00946be91b09a4f016c0148de10d824d4c0448d7f0fae4aac8df9552811b060c0148de1000654b438689fb0d821984118865b046645c42cd8d271b060ae417382f11b0e366402c80890fae206c04695109b0708cc1188269045a360c6018b571336009402582891b3e34b26c1c2c51a7e361a693c0291bc254b438689fb0006016c69388630fbe02246b9c2b90cc234a674785ac9a4f016c330865b046608c48b8859b030600a46f0952d0e1a27ec0018d2705b602243ec91371a520b9c6ca4d298cc2196c2cd870d14ce058433091f309fa1a342d684e31fba3612693c05b046608c48b880291ae634a46938d831b2b47cc27e8fd51b09349e9ae805b10ae1f7c0448087058a36840f48231045e349c0f581f91a7a362c94581df1b2a178c36f951a9b4335cc6c1c6c11a7f1bac3854d2980b608cc11891710052365c6ed82c51b063f5c3ec80871a52214c3f293371a223f743a88da09a5307a4119823122e2365c11784e30d1a546ca8c85e31a52077c0f58d3e9faf44dc7eb4ddb846608c4134822d18062d5c4cd802500960a246948d9f831a30526b9c2e705e247cc6c14183800654b438689fb063a367c3eb91bf0306475c44cc6610cb6197c98a8d7300b654e4175918522e634ec44c8d808307367c3eb91bf10361f6418e83130052000ca96870d13f61b0416d8ddb03064d4c8eb8d7f2556554e8d8939d2a7347cc6b8539d89aa1b94118823304d600942738708a3af0c4c33082310cb608cc8b8859b0d1f4aac2d64183a26e0c741898661046208b432d82331aee45c42cd8da3255613342718dbf0d1e) (q (ReplayFast.packedGroup 6 0x1fb40bf808d00a60024475869300c6207c3ee8089000200a401581e92a0e33b2031c693023a1fb40bf88eb00c61b5c8ec80292a5d018e349811d0fda023403880731b0e350c031951c82ff05fc6e485251b6d373e35b84e29a931b8c4524d339a66149428f8dc89a6736ec29b8db699fb343492c8d7e8fdb3cd408ec8eb011a01f4349847108d601ec03a8355023a47b417d816114ba0d9c52d411d80fa023403d87ed05fa01d403c8053001223ac67e811d1a3614dc68b411d8a2201f43498d65023a5114477411d9a0235246c689fb1b9200a405f8535023a37543eb954f104e34ca67ec07500f201ec029869319fa34046a48d1b1b1a27ec8b84cfd8d26014c03d807900ea1d64678cd171a8a33f46c48cf1005202fc1a1916a99e34b346784d73a2921e923f6c08d00ea01ec475807d0d261fb44fd8d7300ea141c0b08a649ae714dc6a7cd890686345a3f6c46b011a01d4238807b06aa23ac03e95508d27359415c8d4f0fda26b46b98ce3011a01ec15c8d4f0fda35cc671808d135a01cc3f686610b6a1c546a782b908de197c4d686f123524e2416f82d11b76346c6a48d7b099e016c0a686cd19c602346808019001200a405f91e905260a441db83b9062634cc3b581eb02d64b4419f811f0fd21fac3f187c110ba1f6c99b86931b9e021c2b88dab0a2245b28d4c2df2a99353e33092fb05723f22671c04719c5336e6a78cdb19c936663c484088fdb1fb466c4d739a960b646b04d4f9a9e363415f8d7a9a9f0b3416c8d7099b733741608cda9a771b2c2764d29839a0882679c2090161338e366832f05211fb66948d4d00da338c15c808d19e61fb2694cce30586353a671c2b91a76086c6cc8ce322e646a410d820f0cbe45cc3068661265634a2671cd3b041e086c15c865f1ae633fc360854919c64caa6b9cd7319fd36f60ad808c9b330ae4034806d00de33fc330926e9a770ae43308d991a7601a4036806f00d634f416392789a77366415c8231045e023401e80b7250633cc69d8d3903be07741f892229a770ae46de93891a760b4c6a44cf3865e33ca93ccd4924df3a3c2da52238cbe15242a886089b3336648f1c009007a0232386c23104661c326ccd1af1b31475e0348f349b3336648eb81ab0572197c05b80b1011a056c8f18dbd0a92154430595072a3e0aec09051e38cc208c4119826b165936668eb82b9235e02dc6cc826b29f946be33091aea3af0ae433086cd05220cbc8eb51dd8cc2475e8d7808ca2e300a496680bf22d704743eb4ff585e24d2a7ebc2c5068607c41e993b123ce0a6a7eaca6f01ba2a426f0d0d32369376e2388465045a08cc083810b008e0cd26e7c51909f90f561ea93549b9b08c4119826b00f600926d6c6bf007636868ee91b49b3f1984116865b0466042c08280490b313656374870a93770afc0444691846208cc4dd411d84c61f9c40d829d0536047434881b3000d363e1a18a8482ff147c0bf4d779b9a1b746c44d4789121e9269bd0cb0975335603d933e99a73354669814702963382669ccd3029e33f266accd519d6055468b46258c4a06bc6a34cff9ac20b1c6a649ad858a0b7c6c6499b8cc216c24ccc51f26a522f629188bc923307cc2f493b891d70234678814902a6342c0348cd8919300ec35f8d37276d034646480d10a2e14b46dc48c99b4636ac2908da881a303446dd470d8d3a1a7c01240d18a2a3752046c08d000603444d688c90e1a37241768e8e8e1b0234068826b1b3223246d38cfd135a08c411988eb1fba345c0a4870d0082009426b8db70a2e246416e8d9b0992373a48cc22d128623a44cc80ab1232061ca8c8d2e8e1b232467e80d1135a23ac7ee8d17029202341358d991b4e198432d859b08e21194116833313363ce4169870d1806368426f8c0091d70234068826b1b32232467e8003135a1c54330865b0b3611c4118846504660ba41728333133623ac012869d0e6523ae79c8d9b08ca08b4237803f013e34bc1e08d8f073e2d7c06b8a6e9193198432d808d01a209ac6cc859b08e208c4232822d08de08cc678815711920ae417682e905ca0ccc6bb84d7004a00fc04f80a701460f046ed8cff0a5223ac6958a35143e06145374cff9b5635ec18e8cfe9aef1d646d58d7b1b7615ec01a831d0d7e46d42898d37a252138a66fc51d0a52368a464c75900060344330865b011a09ac6cc859b135a3a3c7ee8cf108e208c423282331b5615ec01a8f3509ae0094020803f066635ec699831d0d7e232469b8c610a4e3752596d513004926b64d68b2d29ea3402596c08d01a209ac6cc89ad165a0b946bb846508e20ccc330865b0b3616b40ab82e504d63664118822d0466135c012809f014e376c6cf8cff0a52337a596c9ad165a35de6e6874f1b912cb604680d104d619841188233165a01046bb4b2d811a03444d68b2d0cc2196c1358d990b3611c4232846b0666548499f835b1b2a367c0998cfe9b3f55646d74d77804a33e626b85ac965b0c4c6798b2d133533ce020950c99bf0c746bd4b2d9b2a0c747fa49ad8cc2023406880030d820bb43758b2d0b59266e67e831d1e7123ae66f8cf88fdb352c1678d4e81a30234001847108ca11ac119822f13360ccc06889ad0fda0d5ca90814311d60ae46de86c126c62cb62a4870e91d705144758dad19e123ae7ea89a08fdb03446ad88eb1b3e) (ReplayFast.packedGroup 6 0x9e6349807f09ae37340318d6524fe09a40bf802f01121f5c40d86e90d8208b4119810d06261c246d68503139a0a7414d86e1079a1e2c6c0417f845a08cc6b8827902fe36b2347c0631aca1ba436085070e1113c667e83d50ea2369c6bb802f2a1d0f5611682331afe36bc0168dad01120c4c3ec810d226e4d5a13ccd711b0a00b487d935480a7047403f8d6500c61a4c330808d11d60f5413c805300ea13c48f68d2c80a71a4c03f811d011a23ac1ea827900a6359403186c119f600a404487d710363cd40398d870dba4afc6df44f18d2601fc08e808d11d60f5413c80530032359403186c100fa11c42358dcd00f201d49a0835502c2552c04487d90fda13c467a8cef19d63f5c67b44f188de11ac1ff822f09e2361469e8d0f099a15ec05f88ff14aa4e5c54d44f18e6613c46a0868f1a111fb66b282f11d1e266a399cd971a221a3e2bd8d8e89e311ac237840b07a63f5c1ff8d130af62a6a1eac053003236dc6e6807900ea33c213cd1b100c60f54938811d00c635940c1827887ab46c4046805311d6047403186930a8233ec01480890fae206c13c8f3500e601c46c38d431b8a1ea49328dc284f31d446df411d80fe08c4116811d005200ac13c953b19da069c1df8d0684f33594031807f023a00b401786c104f21fb46ba42799aca01fc08e802f045a08cc19787330219047634784f109ee359403186c10d261c5439787310ae21654189832f01f609e43ba8d011a0a05646c483d50239341602d8dad1b053406119822f06a601cc0a14cfd82b2340213cc05b1e7235d40ac827889e302346b2806309ee34ac2788f3500e201cc360871500b61a4c47580890fae46fc397805b1afa13ec8d88d3d0bd2152c6c544f180b61a4c47580890fae46fc40d8d6500c61b0469284f10dd6476434686db1a0a4ea4a9b8cfc9a57018c6b281830d1d13c627b8eab09e24eaa692c05b11d602243eb881b011a01cc6b386dd1a99335e2719129236905fe2b8817e91df0cfc36b48279ba207dc921881680ff01fc004808d1aca018c47795208daf1b8c961407f801202340318d650dd201fc36b80590dd2011c0228049004e003c00480111aca1b043498cd7104e34ac6928d2f02b202246d687d90fae0c4c89b881b26aa1b742b892ab1a6934ae0248cd700b2011c01386931aca34ac3ec87d7226e206c36e8d4502b236442eb84e31af2375c2b88dad06264aaa6c8c0471aca1afc4778d7e9a57022496381591b8d23be3608715114b1cbc0808730904f335c02c86931aca34ac6d38da911de056496392b90fae36bc6d8881b0e2a1acc3af8db30dc222942d58d1280ff018c004808d008a01246b2882700fe05646c8407f9aca018c004808d008e01fc6a6882700921a4c6cd8dc11b3a07e400087d922d237742eb8d969bbb00240468049008e009c6ee85d71ae937763498d651ba24e4c189924d1b6136766d48d791b3a375635f93ae9ba31afc99a4dcf9b9e288c0c38a389b9f06340c48a189b8300243498d6508e208b423582eb1bc64a7466a835b1fca28cc0c3818d143a10dc52f4d9b801202340228d229b23369c6978d458bae371a413c6e90daf1514880407f80c600240468047008a012436b807f2aaa018c004808d008e011402480271aca1b04349852b19ae34bc79c923b1b221afc6a28d9b104e204c99a407f8a56359436086931b1234bc03f80830a56144446a85e319ae3ce48c0923b0d7e37446a2816b1b22366c99a83d710221fc40dd4d9185d64d2a36bc009011a01140248d2b1b0a23bc36b81591b4d23be0fc8d911b511b5e004808d0092011469580630a22009c3498cd711aa178c3749181247636cc6a08057104e05ac3eb8db10fe248f40dd82eb07ae365a031c07d1aca018c36b851121ce23bc6b04d9183d207aca944d3384d2011c01246d78dae358268bd13726da0432454cd65112b1b2c02487ec8daf018c6b2822d04661d6436b8027005e00b408e810d065e3ce236bc8950eb21b5ca958d8900b21a4c2d58d17029a543c4544d15829a022244ac7590dae2254a9385ab1a03053468b48958d261b5c26b8dcd00c6011c3ac807d1aca08b468087d9226e45a468a95270b563ce444a8313271934060448d010b56549a680c0551a2d215e0c4827a8db301646a646d780c63594a9586d7004e00bc01686d90e6716546a946d9845a08cc086832f1d5235d236bc6931aca08b411987331a021b5c0a28107020a3454189832f10ae1b6479c46d79a021b5c6db4d158ae2373c08e4d018e661a4c0ac8d010fb2548a680c1590d263594330822d0cb6197c119913722d234046a991ad0ae20434189832f112a1b5c98a4d01a42235923f6c59509e91cce6b2871500123404399857101ea1fb489b8dcf0eb20472680c04700121a4c18980f30fda45a444a8d4a8fdb1fb442d92c91aad1fb6119822f00b6016402a8d871a2a0d4c0a14733845a042c0a28d650dae370436487328db31f2444a46d78d2654020bfc313021904762ca8da680c71a4c046811d0fda01cc0318d3302fe33d46c38d9126a636220bfc693011a1fb40398063023a34cc0bf86d7005253d236bc08d00a623ac34980890fae206c7f683450d261b6447591d91b7d05fe046805311d634046c68ddd0052556a031c08d0fda01cc08e88eb02fe018c6dd8d011b1a00a46be4063823a))) (q (ReplayFast.packedGroup 6 0xbfa6c7c3052185363628385b29b17443c88894d29b131c947da433b88da0cea6c3c4930489361613f82fe9b070c1419a4d818a06183a6bfc2d1275135ee54194549af30b1495c4d7780b23f5a6bac05929f535c629194f887f7148c1fd445b88fe116a6b3c2e726891cd60058734965b1594596497d8cda25f26a7c02d1d71353625894949a8b025ca604d438ce253c26a0c493282d34f624094049a6b00dc9c94d3380f63f92696c033255134ae0ba8ea68457017c7ec416d845605b2692c48529dd346e244823a9a33199496a4d1380764d52688c0672755343e03c95049a1b01ac9da4d0b892a4f4a684c2c72645341e81b878f0f1a40b2448c22d1121164636685908c4b1b3c3124d0589ae3732680c04f253d33f617993b299f701ec86e4cf7809e48a267ac4a929b933c625a8743054e446a677c5bb0cf933b60c38ceb891208e266fc2a3243d335e37986050a1d2cb6997859a95d31254a1c4a8381ee52324fdc7bb228527a6116835093a719b433d49cd83b24c924e3c6650d05132e2658250933711a422f8334932f19c40d78250932304c4867497d8c2a43aa47fc4ad278123ce25b87b291d312449fd83c290ab11f43d14691895612d434847ed80e6483a35bc6b70b611f4e02694448e6719a412346d98fa6094a36bc0d704751ade90b80750b591a46348837106e62a82348d12318fd1646023832f05290f8e2c585910cc50f861f1845707c10ade15b9190811f011411f808f24cd18e68b48ff08c4b013427a44f18d8a4d8214dc06b02de08240f142798c7218dc3138cce82ff08c41198d3280c71b24925405380a6018c66c40d1888a0bda031c06301a204760348dbc81a3359408e80d102fe01bc79a417f8a22478c118865b0466023487386850242135c6e680251ab6354c235847106aa149c68c8d8b068617044e941219aa6357c28a8d5681a3018c8f1811d0d261984118823301a204845968d0b08d609aca7589c706863532090d1e30cc208c411980ad165a11ac13594eb132635341a18d0a81a311c4235865f045e01bc04a806d00d6024c04883550c16303457486b680c7478c3498d65046208b411980630a22034404691fb020a23fc2b88595062605fc135802509ae13c44cd82ed024223a20bfd1e3046608b4068808d020a0c4c6b291fb0b2a15c447f80630a221a4c117817f242e264419f86d708de1b620bfc0d1011a478c6b288ff00c614448fd8595046608b408283130ae21a4c238823108d60d54090817f139a23c4479802482ff1a4c03185111aca478c068808d23f615c42ca8233045a0414189869108de15243998daa824309e4237817e81a3018c28891e3023a1a4c6b2865f00de01b404d809900d201ac30580d111d647ec47f85950d220482068c46b08e20d541178a5d143a291c53481af0d6d018e349811d01a20234475846b00da11c403483550536018c037865f00d6182c11789fb0c4a1adc532809725c51ade69e83431a1118966a7851d0a6636e214dc06f0cbe01ac305822f150629745438a4b012e1894510406381a202346b2818300de018a068d1e3023a359432f88ff21ce0a6c941806f00da01a4035860b02421a4406886e52a7d1a46119822d020a0c4c8fd85710d2611bc3f6429b9aca478c119822d020a47ec39690e711fe0a6c8d7921d016a02cc27884d71b9a0be4221876f1ad113c68fd8d65046608b408283130ae223fc08e869301a21adc6bd8dab08df1afc278429ba3c647ec6b28233045a04143968708823b0a6c26b811d23c601bc2a38dcd0e1a4a0c348846f0e120f52237c693023a0a6c037854709ae478c6e6823304620094348808d1aca439c941850f0c0249f4237846b08122154330815b0b62060c6b0492781f61cba42ac08d23c61be41ea815b1aa6356c1178855015214a44be89e9124e23be0d68d3890ab11ac2388355132e264c2948d4e87ab02cc05a821b05f10a6e0298cd905360f546b291e323ae023487388ef10aa02343498d650cc216bc09988ff0d6d23be1178661046616bc6de814290ab337c6db85171b4d0a6e14d8d6087ab0a6c34986610a2204742a691e307aa36ec42a88ef1b1a16bc4cdc6611b7a34042d648ef90aa08cc11780672622346c6de88ef0285215603680691b1a4c4468d43d590aa0f544cd48ff845a08cc47f43d5812a0f54046499b9aca08b411991dd11ff0cbc0824855a3ba144434983d50d6d1fb66d18d852622344a35bc22d0466041c2b8810506261ccc35b84f110a91cce3ac8da68db3368c3478d848daf198432d865f262a35c4347c0670dad13c601d8cd687ab19840ad85ae8537014c14d855119b10a6e6b281832a4109e66d381511a2505fe79c81511a1904760298cd880ff00ec35f91b480c7198403485b480a7359403180530a22060ca9080530a22359403186e92201014e029811d1aad014e029807f00c61a4c6b284d71b9a49fc34782791322051436c8d5309ae37341198231004a09a40bf802f01121f5c40d86dd0b560f520bfc17f1b0909e626b807f1b9a09e402c80551a1d09e626b807f1b9a33f411982310d1e0094134921d00a6018c6b2927f0d2613c413c8d131b0a35d401680890fae36d440d87a91fb21b846d9427984d2018c6b2927f09ae01fc6e68693005e02243ec87d7226e206c0bf82790ae24d5427189cd274d) (q (ReplayFast.packedGroup 6 0x344aaacc1870c661782aabc187268155562188204aaa7122caa8c4ab0981553e3be85cd0c3206e42fb554d871e35323e1c7c301153bd625491048f4f20143d342cb85963bd46ff554b885e24e2a91c6e52a4543de87b84ba89971df42e6867109954f469e88206aa87485c00491fcaa7f0e1c1c28c28aa7b070c12d553b8a06182aa9cc47b28c3061c11c4f4985823d223a2c74524ee0d52937c1c928c10eb623683ad066943769378c2908622ca26ebcdd721b954be00880230341544e25484c4a4b31ed43d9873d1b69401607580cc8daf122436b4ef585be0b148024e1b8586386a0ffc1ff095637420ffc1ff0e8e07fc77a9258a96b173426552598f7652d277ac1ff1dea10cc21f9259060a46b63a392bd0dea46b2966c5171c794966a8281fe9c4f389c1638e609deb4bac0ff4ef3871e0ffa0ffd51303fe3744220843f08663714157807724b254ea0ffc1ff1ba13aa62df85848f4f234c3d341ffaa2610cc21f844103fe54bc9668ea906e6304463e8b0d17a206b477a82bb1de53aa6035837318223aa458652cdaa5e1244219843f08820e9c9668373182231f45868bd1010206b469c8df508e601a41938e66a59b01ac1b98c11161a4b340408cd8aa5f1244219843f08820514a9795392a7a0ccc8cf8e66aa7b0514a96953b86e6304463e8b0d17a202040d68df4aa731244220843f086654bc0a28289074e02c41b98c7d161a2f4447792ccaa5f05148aa923903ba02c4118837318222c349668ea9810237f415d8dfa83ff07fc12ed19100e2433a0ffc22f2a2610fca9784910882051475481ff2a6a43fc23991f9032a090412e83072a6a051424895332a5e0dcca748c11161a323c32280810c4e381aa9ac491033a03f41205533816254b401f824083ff4644a89843f0882102c0d5837318222c345bc8081030e07fa966cc11161a020423983271bca055c7024ea9aa2610fca97849104de11b41c883a7066a0ccc9668ea884bb08bc12e82589d5354bc86780c31d5154be4eb836b13393aa601281011d521a5c35088a49d533f248de8ea916b554b601e80b0aa5704f412c552980d60772a93d1a30e16548e37387b6aa43467c90b8338aa3f140c2d6551d88da0ccaa89c3872a2537b66f681591d2d545601e80b2aa2712442608dccaa231b043618f34aa1f50b4a5487b6a6c701a405a82e18016050a15ec2bd05aa0b2479842bd9bfa0af46fd42cb85c20b2c1648e0885c33d3c1708dfc83ff12240ff82389d53122411a8ea922224d8aa78c29929e147a68c891e9219d54362488289033a0f02a84c06b03c5541e20e8b28aa0b1d1c88d5501807a0ccaa7ec4ab098923a614588e8a9f700340f154f989521302a7ac06d24ed53c620d8f48a59b03ac9664fe180da3f82a21c1d5288553be360953d0e5d53ae07e8332a1d7186c87554d983b2100aa62c1ad07bd4b4e03b92d2a983040ca4ac66925a95156981860aa883126420a84baa49712dc9255439872205bc1e0542f8f121eda19dc49106760f02a0bc27f066d50163a19188a3d306f409e430d861a47a29fdc503235f46bc30553d38dfe1e729e0c56b0e7a1c7a9dac63f2767140c2aa53af850a0f029d5c285078d4ea63bb92bca74f033c11d5259a85a49646de539d88f61b5a9cbc21323214e4e28185b2a71b072c284860ea6db09bc8f153639b2e30ca8a6c74722994d5e1848472a5cb070c972535580d202d29a9c13d219d477608191dca44b096c09ec13d24494d2e2518252a58b04fc962534584620e44872534189124bec11c413b8c7e088a09ac13b02694cfe144819b078d4ce63018644a66b18cca20532f833a5362992c27107814c8e08b84a31b554c56a4c942ea5f74444974529f885a4a7a971cb8d0dae32ea966c0fd004935066a083c104fe0a2c3b686a30f06100420192c980ee0aca963c76d07894b0e0ca819d0049367e11685650cd2367c2d652b9a1960932954c42f082e2c8294fc417184549fe2368356a4fb12742178d37132d49e66a0819907821b443b6526f885a10bc5775267893612745e85265a9d2464292cd20d116201cc12d524b916201cc867524389621eda914c0cf1a351d36236846308e21d32911cb3503722b7290ec46d08c60f0a09ac135004948460c98024a3db464487981e2997b2c8465e81af17c926f61c9876a909326f44e086b28ff71fec4244c698e4a31a28a6c4b5028245328f4c56b0e3d478e1c88024a3bb19a41244db58f0e36d28ebc195004946be32e85aca35b0d5c87d835a9b3f462433186f30eca18143c546618cb619846cf859ea35301242ae474da1fe1d342395181808e4c2a8b8c047244d45ae14b83e0a253433442a50fb80e649da86ecc2906d6321281bc44d1fe309fc17d4fed896a45327f2c39308e53f660dc824c9faf1a6c34b878a9e6b0cec1e44eb988e643fc18486b299f3136467c4eab80ee22c2754cc330dae2d6a753c28b066d378e05885569bbb006c0f14dd787020dbc6084dd1870e1eec8a18dcd86e632126e3c7231f69371603682ae9b8703241884dc185120cda6dfc3a708e536f625b87b69b7712443348103049236e61db83369b6f1d0c3594db58f061aca6d9c3090acd36c642584ba9b5f0dbc63b4dab8ce2094a6d4c1ad0499368e25784729b3b06e46cdc67104a1166632e85989b2f1c8c3d24d91850e) (ReplayFast.packedGroup 6 0x12a44c84349a19220c441d824d06920f6a9f1c2a328b53736adc910e997b48bc9e182408acf159c8a193e31b992fe65fc8cbcaca31074102548589565212368c6d10edd209e0178826a2ff45fc1fa564f8116204c8da564d887210fc1cd42e180d20b84059563d87ee11ca911d6432ac92fe65fc9222a9d70a04a75553f81fa52ee0cb82409d0711247b54e6b87e211221fbc3f72c79379e6f38e8303f239aa2b3c567057252eca9f564b841e4642a5dc82929755926adb9508ac8f010405856458c7e54eab21c01b002a050ab20c5ab0aa558fe17c82f7015e1c22b1ec1752c7158ee221828501460bdab1cc767073558de09f8358847b120411e4dc5855e371403b821cac6b089c1148b48ac4719a40cb9622a6ef06fc9bb5485887e52128eec49523b957ce0d695f2ab2f565c126563380ee4552b18c4a9232158be5968730ac5711dc1d1562381fe090ab0bc1c50441583e23e87a4aa7b04f4a9e8024ac171ce47de5603831253223dec30308fe1ef2af8c48f054153161c6840f298931a63918c689b5f08b487f86691122159487993528acf159c3dd8daeab871d1cb0e54ed871a1264ae594ed07b9541614096229b5f450c6d75469890257c2a19c1770cc50d067a983410f7937361c38dcca5c713ac2ce4daf8ace36bc5bc836f172936be97181ff2bd236ba971c56703fe582a889c2710741278e3be9466905312acafe4567a97658ac255962f0ace5414a5d962b2c5e159c5ad81ff183212acb014567895612340ff95ff0ace2e145c68b49071a104425092e3090620a446383a12c1e1e822b3d5ff095612340ff911313ce278c5ed8c972b8658948648ca91b3a445c65592bd0e8e1e0490485672235444eaff84ab091a0c14a349112a5c720c495e87470eee50cc88d51138902442446887d125c6346c06788eb0822444aa34d11719e20c140ff910911a21f4468d80cf11d643f419990ff08e61cac140961728d21acaaffc4ab2bfd58bea5d914d2c5758ac1b98b78a227120c889833910561c8446687a0ac5757a4b15562d8e420cda9f6c49f27d9575eaeb8d1aac5707fc1b98c76ac530a0c3968336ac4f1acc6da87410f6d589624495c6ac47040419947698ed217441cd5621881a572aafad6212bea327ab10c423082232c2b0fc38d0741587615184ad2235586e2e9876aa8d35864a344567860a0a9c1a986b30e56159ab0cc39908e5585e35780230735585600d800d020d584e00d8106ac230624a0c560f8e4209c46c15459894a5162b06c5030ab5582eaf48c9eac13120c6cb5607884243dc69e560584d209ac17c5603ac0610ecaea8aeeac07442ca5d5601807a041a883c4a9220d57fe2469458abfb123426355fb8f124af2455c5230dc622aaa17c4b1285d57e62528439098557de0c683a2a96f1864a5b55f5882e325aaefc2a311fe0d641a6c46d069952eeaef837f16d549fe12781ab2976337c3d4927eabbf577c0ff95e9189d57ce250883121920f6c126829702220d52abbd577100157c688688452bdf108c25d5377872a337a1a7c34f26ed57b621c80ba9177233421488baabbf534c40288d32212577aaf5c7d5118d57a688488d10fa25742af0c6cd2bc10aae1558354abcf0cd4af2c0472bc71b1c14955e180820a4aaefc1ff170a362c62755dd8d861c2c351876eabb71b1c19b55d98e421672aebc80511a64422aead5b92211574e37590faaba312040c68238ab9f0634a0c55cd908a572e24c84ba915f12243ff90cd115d572601f819eaa0b0c14a8255c78dae57168888d969b3b12846ce5505a35a5412ae1c4890ffa231c457cd1b115e1e92ae0c7ff04714bc602792f0ab7f1b0c3b755bd860220eaaddc4a7098556e646887d11a7956de006801501611e9e24487a71a3556d619c83352b67011c9984f499e923d82ad8c047008a0f028a8c4b322a153eead294fb02111c5e38b85b4ab5f00240d055ab878a012c1e155a58026002408455a38966131a954d2a92b494e562499394ab1f563c02083c09a2714446895583a7521e529cac199272a52320ffc1ff1ba1559e319862f165d541e38095a30f4507fea83843f03fe560aa83d5ab0f76450cab352a9a552541aad6d2390e2556aeab390c5896a43126cfc7471b3d56a6361876d2b4f1a8c38555a5a55232c2ad1c63327b156860a0959f8aca1d1c2d8559d8d8e1b0c1e3559b8a0651525fcc1b1035a2fe2accc6a90d421e2aacbc7f9101556563648730907320e446055938dea1e2a1a6c7a90699564615182f8ab1f0f04ab68290a45748ac1925469a58a0d54a479468869b0d342004db78e7e36daac6c6c10e16562e3508730ab1307540e78024ab0f1d14ac2c07706a9560e1c2837f180d1d163a2835aab031bc493b557f9c1237f41608dfaa6ef03249bb532f8cd2124c997557d8ffe534aabdcb290c4e3322abcc5d10cc54ebe249819d275d4d4e8789352aaef1fe410051d7892608b4334916711221cd48eb55758eee1e528ebd1d71b0d55ce0be94c8941f283c5098024aae308b4878866914254e56ab69395078155be46387a2aadb0f0436883c4a88712bca214da3871e368aa5ac6710c3652d2ab5c4870f4555a62ec86510b01559e1b981ff06fe310a9d5c19b2755559603881dcaac71bac8ab556180d202c2aafc049244d557687092e8a9b30e3ca6c555b8af2))))) (q (q (q (ReplayFast.packedGroup 6 0x34149c5573b8a964dc2b9cc0fb02c543e624490f91a8d5cde07d937a99e7086c05b44e380d633ca01ac03509c55cd602d802b03ee022a9adc04b26b55cce3918902ae634a9c045572f8b22059ab96c02902aa0222271c57f09c55cae0568b22ae531c843cf5727863e46d2b92c06d00820b9405a5723900a1b5ab90c5bb0e4635cab8fc48f04815c7637286f105f55c6eabf82d9059a3cc2abbc1872aee5182b8cc6650d111b662e381170db15c5e24387251ae51b6633786d89b7f12b46df5715882e572ab89c18719d65c46899961aac9f0c7c168964eab670ee4ad9529b80d600fc94d570fa3720212960c029058a4b024ddc02d13755c3602c82c501115c2e2e085b718655c2601d827cae0f122cb6b84c2955317042e38aa8ae0b01b415955af802a56bab81c0fb066d5c0631b867ea4cb12a493256ff835a1284b4756fd8cce0922b7dd6c30ced576644e87ff219a346c6a380cf2bb149ae675926b04a15be669e926b132d5bde380841b0f3951c68e188548aeb18ac2e6866d28e2226c44e887b219a17643d1879f08aa15d441f56f5891a3f6a45fc4bb232619fa445c88b117d5bce3a085acabdf11dcaf7561b8cda187c33d5497a92e44829c7c07313610ac615882af0d2e4e3aaa7c6712a9d35c60168d708e6b08b439a4fd989423f629bbc43d26ed4eae22193aa8543123415055418d86550239fc3992c350c3639f830cade311c4029872108ca0ce2b77c02d1e714da601d9368a83f1254a0f4c21835630827efc0711fbd400623d9000a0130b4c15d9008ac3308c4b0c56ed82620592474c6c311d15b6e30096daadd75ba40864e339c6614a472a56e980360682b48c2892d215b9e009800902194c5e6928c50a00343dc11d4e2983264c5a70dce1b20020b147144e1b85b6386ab72c1172cdd5b8e8889196adc312744cb56df80ee0c8ab6ec17d0439471624e91c4a697045c9a556db80f2143ab52c013001204126f6ca63085e287238fd6a51bd90c3e187871ead7b40f471996bd1ca95b6634b850eadaf119c22f83c2adab0664112519581b24652b69c01b001a0422b68c57f1ced5b3e0b981a0ad9b0aec1688e1ead7f09a4b5f56cba6f6155ab64c6350c6e28a2b63c531208d368e1178da2ad8b4b0c12256c3a9622272b60c47b047540f681e90530a3241c2b5fc26d06695af628b8e3ea07b1494298903ca62f174498b56bbad762d8c1b78b5cad770dec1b28b70ad7318d45b94e85863e0c7474256b7a32e2922b5ac6c30d8e0f0a7e0c62d0c2a2c9a6f2c04f1bc90eb624883ac9c43124c9b683c5078609a49614e159f82388415d8e149f830b441628fc0ad67483430456b183565a3ab57c4a32d1d0ade37a920d056d5a661349698ad5b035c59c56ab977634945a040f581ea0092b54c38f2d4f12c41ff531787224c5aa6ac66f29aa093ab52c14d02a23812b4bc0732d2d5a8e005800902854ade6de84b7256e464275cc4911d715a860be9340857b0af46ff82d11e655a7e2e787810c195a7622f87b6acb359643d1569b815a0592b4cc26b05ed419683290810a4a3922b4bd3150fe6490a9fec49127f9484601f9211016d5a561c883c8ad2700fc1e45691833601428a4c66f22915a3e33794d504a15a3606c80d5168936fe6da87b687630ec46df4fbf871e3efab45cfd722755a26572841715cd40460cd819302793fa67f4901105820b6471050119c2a0b347e04fe99fd2395415f90109e6b1b3c3b64de5892201240268f3482af055c73b81531c09055e0ab81591bc95a1e236846307911a8e28786a30ba95a1659c955715995a0e0c9819b25895a061c896808c0b18149275681832605eab3fc1c70c7e182ab3ec07100e63bcab3dcd9d152d59ae249822d23c743fc8f18472acaf0d1c1a18f50a25f595c8975663893a59ea897d663225e59ac5ff56639876302c1bb8a80acaf598cb2b4d278d461a5c3b64ba584fe349a1b5d67d06d60dbc1c08ba4acfb292c5288369148d0dae5e4836b17551cce07c8732acf711f425d566dacda59e642a847d21f159de8669196aceb59d45da836f149159d61b1837b149559ce249822d0d52370c7f2567189320f72b37c4a31a3d59b620b8bb8acd70d841b28a62a9af19bc24e94d68b6b19742da5669885610545305667878a1d7c9635665910219fab2bd65714da0dd452e566386f60dbc1c08bfaacc318dc3cd565f882e2892963d56d258d17ce33685f2acbb107454b565b890e30ea6eec0131bb946563948487232959662438bfeacaf0d8c1b48a5aa25f0dac1b08a7292fb44bc4be4349894608a41a4565381520592b16c4af132157f609891c6840312acafe8201228658b4b29820122860db4b1656558946265ab29c379188558b66038367182157b619c804b283521ce22580ba8fef01dc30547f5887602ea3dec4a5098d0806255913f0402102c05d4201acaa56e49f384ab0f661ddc8a187bd17b62c6463b8b85094621cc64b81ad030e18cc10087f50fee20c43ff83df08a65182a01c4890ffe433468d87a5019e58b2439d19b2bf232ac2468997189e4be440447bdacaa56e49f384ab0f66450caf696530eee58d4439848d0f7a31f45bc940316191ef6251965715922e345b594c5071a1ef4419565786ce575457f5655a286159c54484ab2bfa0d9c53d565396922b74a018be4ab73) (q (ReplayFast.packedGroup 6 0x6344f3844109161abc963846709814b0622080baa14b05f4b8f90a50ace243407b93e713820de44ce50a582fa123c122866914261aac34e872f2ae213548528a0909be16dc82550a582fa123c4a1824491fb05f4aec8a09214a23f448692c1015e0e144ce52c18d4a1a7426b84d50ab2089422292c0a14b27e4852898d28ce08d423e885511a6212ca85840b08465b52a33c96d031a5e0a852c69d0d5e4294a3389f908821dbcbc350a589ae136caec8a092cfe05f434e86af2c2e1db485254678816135c26d95d9141259fc50b869d0d5e21543b688cd0f9a429430c9467038a41d42f88f2aaf0f10ec67a90a4af0b02ac1125783abb2282447e9752a14b27bc35286af142e1e2c30c877d21495e061c7843307895dfe23e9440aefb0e3c21984a507fd5dee39489c0aef344cc33f49ff8b7627fa481c5c712055dde0c38938aeeb244c4b481af127d0f0e1e4821907855dce1749276aee3384c15f8f56adab04844f396d512d95dbe9ff889cadab0e7409095d914125d4c05596d491fb135c26a88fcaedb16fc470576789b2136cbb34d69845a35a2bb5d0c10e615da6ba7895eaecf08bc33149b78e461c944db57658bce3bfa1c4c31d07124edab93c4a723a51a1e3338686abbf1af4b934825863a1e9a1c4c825071140fe25895dea07b40f429185390a5e40fabb1c5150a4238d2509c72314255d8626b84db0c115d7e2968e40aebb171c4c088e0931355ac4a44943928604843dd84ab0d5e1a743b6861302425d3c26b898912da19ac7c985c711c21dd44c88111026624fc507d66f129d2626355869d0cd21cbc7d887571f25250e4a1869d0d5e1db24a1c6ab0d3a250c334872f02423e7c4c487231f61262601180190022007c3158a0e92875d3c090896d1312135c26a85551286154abacc4b3219d250e26b8f7f0a224784baa88e1070a0dcc347894305da3d2abaac0ad0266250c1b6894e9313135c26a85bb0b8e15544b188e10eea02ac4c081330222244c49f894f0c5a59ba090d74f0d561a7426b84d513125d5409097590cca1a04333872f12c615543918f751f1e15ec2df8e7b11c25d6e0ad91e0aeb3262487841218242257c33389df0d095d5634e86af0eda3ef2b71c66529c935a633390f093131a74357876d1ad1048626b84d513125b8c0908d570a262422b71d6e309b2136caec86810cc5576626b95d90bd55b8e4c484d71f125b8c28a89091f4526264c484d709aa3df47b68d530a36277c7b8574f89aa5d3c7b786752e9e5764baa97578a2e3e32baad74f09ae3dfaba7c6752e9e5d4626b84d52ea23db428e8f72aea3144c2948f82ae9f576433a56e389ae13547be85131f11576628886a50d3a1c22966c531259926164c2966f13a124ae4958cea9a4b0e3c2489450941b5b8c69246d989461b62497d43f1a8d19d633a869d0d5e1db47c949099ab6277c7cb48fd815615522bfca0d0cea15fc472d64f0cfd15fe2bf892f09aa57622bfca0d11ca22743ff90cd1a3615fc6a348e58cea23f4352869d09ae135433f867d0c2619bc33688e50aaa5d3c2a948e589ae136c48497512cfe58944725751ac4a18dc46d4909ac4a2422497c67511fa5b0c4974a0d8cea2622497c4d709b619fc33e94070c6e19bc506892f2cfe26124c4c4d51edd19d633a898893bf1a04878498189ae13644c049898d3a1abc3b684d51ef1260609885ae922f122c2634675930223f4a58889d11721a74357876d2e9a19d4309848909ae136426a87a32aae23443e88d1b019e5d448d889890c7e24e433d866f122e16bc09885c711b526269a0817d2bd219d430984d70032004426a898913be279c50b85570df21e743ca840b0eee1df41e389ef25ee12c48bb4989931219eaba8c61300460064008801f141e24bc4e9863f14195d3633a86412e9a555c49749dfabd2555cba980ab127119d633a84d509ae154c2aa86a50d3a1c2c05782f5015a0bcc4ef95e92ea5277e11a86ab0d3a008c00886af003e06843b683c72e9a1cbc08397512bd2277aba6c6652e995d464c09750aea724340ff89e6aea31354ba8857d8afa3dd2ba8c4d51ce919d633a9743ad86444233ac9890cea5d0aba7c0ad0e155d0e26d84d70c121364a8f87a91f452626336866f09ae13644c485af0262171c48451118c5619ea4e5c0af0e1526062bd85790f4d24ae8888d4691fb23f434e86af09aa1db49a097431f3d23f630989cb13fe23f424486ab0d3a1cbc39197211aca282487886811f6923f64e589ff09ae13644c08a031256282433788fc9303135c26c867111fb26042d781312c4a23f2495c63d2aae24aa4e5d74f09ae5d343328a090cde26043ba95a10262272c1b988fcae9f1354ba686651412576433d574d89b21354a72859b2e971c8406787a6ac9f175c9a051a9807a46a296bc6bd2c9d0fa61f492d6a5632d3c0c38ae2828f01b49584085828e0212ba4c0572e91368602d802d1b415d2601681f105aa022a960c5550e1d00d602c92c123b600d2a84c20f2a114cf602b933cae8f3cec1688e06ae831b249094efb8086217a464c57b119100d635d80348bd75d047cc8f8b0a3a3e022f3c5e71df617ac7c345e78bd2179c78457459d965d0e2eb8f78ae7b1af4b9e5741ae823e342908f7eae8314cc28d8f82a0570b3c815573f8e021bfc617573d863e0b3c8da538b809e) (ReplayFast.packedGroup 6 0x279c0888a0e803300440c780030242184c26b84d90e8e16bcafe81110b762612008c0030242135c011801909b213546b4801f00225d3c4b1893f0b6e08a44af85af0c8218ec08889132eea077c4b48d431df219c42e685731011004600896e2803f35a40018121045e5d9c25b899113be19943d9801f002228248c8952f0c06191c15a85bf2e990ad6b9988db030e3bb200fd76d12c50046355869d0e421cbc3328f528007168415a801109b2135400f80031ad2136c5ef810c80070ad40908613031e000c33f889d219a0f9a001c0030b420ad432d4675a07242d43c790ae8cb7279c4db8fb487cf5d3c4c440038b420f9c15a812100061a043dd40038032004400f90f1045a539408680028b430ad4355869d0e61136e355869d0e62136c33289b71f1d136e355869d0e62136426a90f10b4226dc6b243e7856a0f9c34e86af0eda1aac3988fb10e4a5d3c4a443e793ce35a415a812107ce192c321848f045a12ac355801f09b60c4433a847289b7048426b84db27e647d43d4877287cf12ac49984d71ad212ac45086a5045a048432290f1091e56e4011801909b644fc3d4861103ba4f1c1f387470cb51a96352869d09ae135405585570e16238622289329143007c35582b5045a12ac24788a108e61d1c18848a1891e12ac01186af0cea253cb2689328ceb008c3578fdb220a0e6a15ac8a109560ad409086ab0d3a279c39788e1239a19d49cb89328ceb048415a8d69045a43c434e88a10956279c355872f11c247348c886751286192a470c49501ee09040b3833712660bbc9ad48a1856a35a43dd869d0d5e1db484b467591e6282499c42b591c2260448482b5140515fe08880cf02c10ad633a84b512122384352869d09ae13542bf82b50aae1c2c246830500461abc9758d5b2c9a11ca15ac48d060a1a7400880ad056a056c08e833325d60ec414942b5891a356c15a457f831e1a9434e870923a615fa33ac90911c2048439d86a50d3a19d438491d32ed119d60c786130cfe144426c84d70b5e228493c86752ea9228645087cf1136432408884d50df21d6c390931b142619bc12984a313a1280e3dd8f968aff15fc4af48e18e8e5d3c470494f8d4a1a7426b80190022135450148e1929e0dcc47053d1891a4fda484c90902414cf67b796d11f1d4b6e07d91629bc702ac0b24a038e16378a15ad727056a4baa4ffc485064208ea4e5c62b0cfd24ce24784c08243272c4998121031e1a9434e84d709aa27fc2aa85530e1602b48e689e72e9e5d724ffd5d913ce5da24e5c121031e576449989ff0242063c352869d09ae13542aa85530e1602b448149339f1604840c795d909ae135430f8f970f525d844998a030aaa1a9434e84d709aa272c2a9527989ae13542ab49d18e462742481c5bb1205432e23e8d9690935b84865950a8cb71aac00f865b0cd611cc4248310a3a75d4426b84d51ede5d5c7bf51cd89ae006426c801f239a16b2554c5bb1551464e2928e309e6f3cdc33c50a5a8c2061c9e8502b90de22827bcd19309753d4e02990f0941323cc86b8a089b7319147d14db185a640aa509d74f127d27e6b3288d093df3ffc15d901c93cf08b433490f093af128cb7c4807900e5c02499c6370c3e24ca4e0c2f30e1d267637c879c931b5744a1485dc92db108c23e91212832234c22b8db09093008c00884951091243626c84d50cd203e42cd484981ee1cde0d28240831f063c35586a50d3a1abcba7896d0e6e11f4241848713f2279cba9884928de03dc3978a131d8e36e496d4737ae9e25b4355869d121a1cdca37872f14261a74357876d1f611cde4fc974f12da1abc4c689e709261e8c469884b2e2a1cdc4f7840b2a960e3c93c498d93f2108c39b8939a7fe2112486d753121a27041ce86ab0d3a1abc3b787310e4a3ec2486d753073a5d3c4b686ab0d3a1abc3b790c10e5e284c7d847378d561a9434e86af06e25c5425d950b13ae27bc24b898d070e0e0c1be890d133a212409782a323a5063e0c78f79031e24e40be869d0d5e3d4c33495710312279cba984930eda1cda7e7d0e12a151cde355869d048203dcbbd87371f613d4e0be818f127206247a94f79aeee25b27acc4331f9d3d4e6c389e6942f122cbc04a098d4a1abc3c588fd896e53723b9c2130c21162633494ac838b365c39188cf10de16220c7d617214a27e447e817d031e1dcc10e81ab1ea6282431f8a171eb2105c4f781c5131a12743388251225220227acc18f0d3a1abc3b68f669ea71dcc26b84d50a223d6420b89ef039a190a3b9c6a50d3a02ac0548a09133a1c3c381842d1ec1063e47e821b0d4a1a7426b84d5031e279c221899d0ee65e0c50447738d4a063c4f38443003210dc93b89ef133a23f410d86af0c7e285c3c5877d1eaa0b14708418f91fa086c1099617028a07a434e84d700320044357839d1ef21444b6a8773087a063c7078f851e0e2674149933d1e863eec15f91731ea53de610d8f7914115e0e38787032cff3dcc7c185191c113de61ce869d0d5e3de2b0bc8fd0d3a1abcb0b821b2ea60e74b3f843d2daa28247bcc77309ae13547078f791f095b564f7839d0d4a1a74357863f142e1e2c3b9877d1f7559fe852890d13f20e044ce5617aea642944fc8423073a1a74357876f1ecd3de628c8f789eb337fc7ac85191eb5519e7e382c51c314296852896d02fa))) (q (ReplayFast.packedGroup 6 0x77447740d1803a034434f826b001e09b400b86b104de067c239808d2e361dbc0ad83551342364c1a18d20833f1a7c358848f097e1dbc0cf82f9131e111487f419f801e008410a819e85f309ac13489ee803b034441287210d4e1a7c007801d0982123c47382f90e4626cc38484c70e150be6135826905f1239e3928824898f02b42a781050b39034641288e7098e02ec247848b01a21a7c13586b104d21dbc7a1898f063e3ffa068c69f001e008435880d123ee1dbc1348fff13463bc2263c8e7098d268e18f89a291cf2094136826f11ce11cc47384c104d209ac6e5822d0d3e003c01086b11a960c7c4c790c701a247dc3b790ff93463b2a473c48f2f4e12fc245826b0d6209a447386ab2b7e09a41358f4291cf12fcb4c848f091611d44a0899511ce059c88480cf11a21f4411d4f43aafe519a412c05321fe209415c86a70d3e09ac134870b23792096247848b0d3e1ac41348f431282263c3b788249e87122c34f86b12f5648dcb024825904a3d0abd5c4bf0ede3ef2bd4c0cf02cd5e9e007801d028a04140ab40d184d609a406852378d5a48dc35895bf1f615c6e0078017003a08b4082808caaff0b4415d8e24924324840c6890e9e9f5c6c79ed57f1e9e0afc79e55cd881a500cae657a58ffe4334b3550e1a24243844a757a3830e06244a849a39346246c0c28944af431d1c1ab579f84de353279fc321063a3cfab53c26b04de5a9abcec1a704395e6e051828105ed5e66038807923c15e5e392872314ed539631596fa86b70d6ca728354af2b4a74486579383fe2ab2bc8c1ff14d538bebb18e2e85f30be4355898eaf1f004c0048106af1b140c3ba50db837210443be84a121b5132e30c84ca9a6f34dc128578b9ed23d7c3c68f60af131d1c1ad5787835e1884b4757838262096abc0c4b3025e0962bbdc5bd0cf95dde08887faaeeb12ccba857718d8644ea904c74724115db625390c6acef59dc44e576b8246000ab86c48f0cce4eecb868244aed31e143c086b2aecf18844e95761819e43d2b86d6312dc62fc29a5c66f269553262548daea91f5324b86899682730c140758139291d5d76319842f2aed5d5e24e9755885e59e27f6c7b909561eca3fdc7471fd9081e10387fb09755d4e86490baac0f11dcb035751a19e000c8c8574f885e11f442450f7a1ee5182ba6c42328e126360c6898ca96b06bca5a570d90fa202aa98c7410e7a1aca6f0c52b22bd0a7e01682bf00b2378414f432d86520cb4239551b805a056428f9530a3ab1b8ca8d91d52e195cce052809900495cb616286dcadf300bc295805929e55b8e061804500054dae297936aadab433c22f8246a60f1b949834d1580aa3452b68c7150dde1aca042c05500520212b66cf951d3a053c7085665a002599487c56c5896e43cab41c4e701fe166ab35cd1b1a8e599606796278e423462b0bc47d0f465766870977eab13173433685f4aafb06fc0e480f4aaf715ac39e85b0a75b3efc3c550d18a3e4eb2001c00321a136fe0018dbea4cb000c932557180065b12710c0031c413ae60018eb8a6db000c9b6501180064042aa5c0032d05478e00191e2aa7b000cb35521180064842961c003258554be0019588aa57000ca9e52e580064b92a8bc0032c4d489600192249b6f000c6db51d78006475aa74c0032a5547a600191e8a4b3000c92c52c580064b1209ec003027904d600181348e9b000c3a64db5800636d2a72c0032a2d2ba60018ae8a95b000ca74539980064e62a26c003289935ee0018d7a9fbf000c7ef51f9800647e2359c0030d6500960018024a8a314acaad53ff829e47629f9c04b25ed4ce62e694968fe71fcc20182aea637054408f52fd8e4a1c8c62548ab83fa22aa958c6c10e5d49e60219296a46f1b0439851d380da0bb495951cd8dd60bb4a7a515f9a5a476cb9649bb80b226ea679c2e919e543c628f8da0a16b0b44aa24d1d8dc6019c68e5097807e01ac10480b29ff305cc879845f04893f2e2b287472312367c94385ad0f0e1e247e0c13f0a1d3d6633380f90fa616227a9c22f0cce4bb492891909e93096c30385b29e2b108442447d38aca167c3e991609df3000c19c83350186457a756c17f06690aae00184ad060a0e3c1a8934504665bc4ad880252cfa0aaa6b4c46d08c60f0207ac00301d203d267cc00301e24bf2571cef71bfe07ac75e4a1394262b9c2118ae2942710a42178c12941f06249584a099f8255ea0bfc00302fe02324f3c00d246d277e4ef8e09058a3d3a4efc2df058e37f24e8c19928a126de24e968e931317c47c0498588f65c524c0c12f29bd25a643e886c92c7171c33f495f9d5a22724a7c477084212ea413c2d5104d252625887b492871ddc48948a1894a228249fc43322ed244e25587b6921b129c88d490981ee0cca481d56b11b723444409700914310cc9a84773aee23d1a357d57d11391aae78a82cf1e911a96890861f28151a7609983588cb7502cab545a1890e1f2c3d245738c6e19ea26dc48f1fb513661678e2c8007000c67c44d78a3a14dc71744d5aed61cba237d6cd1e710f9e2e68189292d0ad62579190831f085c122412188764baa011c48b1eb1007e7fc82c71f95006618f846e802315ec2bc8e7a80075d3c008818f0006006448191cd13ce5d7200cc011031e000c00c890d2eba24fc008818f0242184c26b87470eea) (q (ReplayFast.packedGroup 6 0x24642bc400180023d1418f8579ae763e8218fc0011e8a0e7c18f8f86873f15049b8431f80023d1418f8e111ada4d9c7aa82c51d9a07e401580590a46497218fc54f26e100067ca8ecd00be3d5401b86c500023e842a592731c220b440ac8d0305d63da40a4839f09da4a5c2b880491cfa0c7413a8815102e1f943ee970e80033b3402f8f5500020c7c1a98e1105da010c05a43538c2601f416881590a6a07e45328a2905d6089218fc6131d9a000401b85110a9e15047088f8705a205640fc90d12a8a1f647dc91691fba0d4c17590b91ed228841b38d34800300dc18f8fa1000214442a785411c22059c7c381f900b64b5c44a8fb280030c7c7d080011c220bb4099938e8003051401b807d05a214d40fc81670002439c3ec8fb322d2577a18fc1450a9649cc708816705a2012487384f11f663e1c35e831f21e105260fe81f71f424984766405f909e3e1c2bc8e1100be3dec984913080bf3e5402f8e9d109e3e1c3a885ab1f71017e2bc8e11029239f401e805f0686213c7c3806f05763e543ac8fab0dd2152440e89bb00fe20443f3931b017a1d5c7d9800f0d824d64b68873f004926ee4278f870af238442a486e9063e44047d9481d9f2a1d447dc41498d7e0aec18e8149017e252c2bd8f948af320747bd915f21ee3eac40e8f7b0d7e016415d8f9502b226ecb7c8dad1f7215c42bc831325563eca40ec059109e3e1c15d91ad1f56207436e8d091f7216ac74e481d805a207440d9169196a4df4aef85111cfa439c7d951ad909e49c47c3515f8a563e52427c84f22be384428f8f94a2bf213c8af91ab9ef6144c7ca515f909e14449949130909f457c4278e10a2bf3e5401681591af944c67d590f78eb23e52427c84f1f2932d601686b90fae2044044837f2369213e42787591f55213e15d93111d3a43dc73e803d196a056c408884f26d23dec2a790e71f66577c01b8ecd21ff4d947dd50f785763f9c7dc88c91ef6153c37293591f7526ee0ac89bb23ce274a413d15f104e39f4b718ecc8d77152c2a88f7b1c2215e435d802f00b60564a7950e9831a1772870d1c3224142ee21493d911d13f3e1dc9330800b00bc0b480050c721f640454f79801a00240f143e587da0f940bd4f7784625134b784f3f8846400278acc152bd22d5a75cc7230f4d36c66d88f389d3711ec421884521921ffc85d81ef047125be23b896e869b12c41a64e959506507a6eac6152b1136ce3349682899712842654d8188ee3c526bfc18d21dd3086291976293b314a496649d380b25cb2271c03f09c524fe252893e938b15448e9414785d2051a4e1c6bf2e111d36234874c932b1cac6d9499384ba47b24c7c22f26a525be20694ec92cb3774a7d4959896a46b2493c297184123c6249957091d311fc87448dd8962545a019c0331afd209616a8dd48f8f1b0447446ad89425312353c4b124b11a7ebb487b2872f0e5c3b5426fa3225dac8e3426d9ef219ea00bc395037e487a007c017001e1234b5f872100a609b413780d1895611ca007c01704da09a406896bf066e430c24a80cf001e1a7caeb89588d3f003c06795d711b9034606880170d3e1c8435383710f8e23c2353c26904da24244938491001e0dc4134826d121223741c18d4712ca264c46889c30fa2209421e86a68d3f005c4c787210d5a1a7c4b7872e931f005c13682690666005c24a8959092257a44ec496f819e040c3d3895892cb11ecae64909892a24224aac4ad27c50346135826d12a9005e00b826b04da03444aac4b52f4125460dc8f0a924f1ab434f826d04d20ccc49396be929700cc8d591b4928b3e447bb85791f5d2486b2b8e9b068a3a5248ec2bb05a6406a353c6a70d3e5814b4c80ad0e11246e206838d2c5523de25a84728f8f0e1c1b989c48edb18ec6c046b18c761a1217cc6ff05f1003e00789d88c3b18744e94021819e458a007c8f711ba1f1c47b88dd0d3e003c01086b104de09a40d0876d079212441be9557123523de46e892108f625dc24e88f7123a1a9c34f826b04d20e0c4b7843d2c7d23de24d849921ae471c4e1812f070e23da490c40b085a108c1be894b128a265424889209297263c4a2c6a70d3e09ac134963e8f8f1f1c9a049418b9a263249dc0fb066524861378269121f5a841e048dd91ba2594487892112a9243e4a0890f085e364c49d48dd9282243c23e88dd24fa24ea46ec4b7045e1a9c34f86b104de237475c837d1289237646e8941121e43844a848dd8936252c9f4838711b925064a089559ce2255273dc61928e139c620b89b293df234c4259714928327bc21e8383128127be4f7979f12c9366623e84231f9e44824f7c9ef21ae24ea4f7c9ef0816364e24e96789a972154690d1312c3527beb5381ab0ce2127423e89ef12a2108c69b49ef8d3e1ac4134876d0b9a215430c83c7119a05f4a3149b3893259e24d4c63b0d15269e79f8e7b06420c7c73849a3a1c2115cb0849a1871a58424cfc66f233125deaae84ba899706e4265497188f643da490c4af04d609bc0ec8d98923b127424c897691df19bc2b948e78c6655da412c91d1a7a252a3e3d7a312411dbe18d883a85f30be425d44c78bfe16ca17cd4270f35067e243972081a303444cf837d138903461b383711351007618187c6802f12ac473801d04da005c010826f01a211049e3848b1236269c239822f12e2) (ReplayFast.packedGroup 6 0xbc1758f6905ce3d1415c826b1a2a5d2474e8f092dc63e544648e7c80c300047bd800505da38441758f6905ce3d147ca80610a56209202bc5192e6900ce03d92f6800b3e54019806100ae3da470880051d9a00047bd852b104a3d143638d3e80c33e540ac8e1080af00cc70891851e12015c0008f7b0a5601840028ecd00721bac04387d9226e3eec91e80e11cfa56cc7a294510bae3ecc7d08e8f0a8a3ee485a8f8681c300047bd8d2d2a4a3d12030c0331c22001476681f703d63da48c28f08806700047bd80051d9a00e46b6930f1e8a00cc0308e9d1cfa3e540a580011ef615ec05f86bf063a4cdc0b1894b0fca0b3c4298f691a5a48d42938fa080c33f7440e4033807a00cc0008f7b00da001476685d71f42154467980b7000a1bac1108551247a3eea019c0011ef601b40028ecd00c208440194061807a00047bd80b70aa200ce2eb8fa0800b1bac13580050bc600cc70889c500da53d401f932b1f4226c425685e70412138c6868fdf219d00ce0198f4500ab4e1c7dd403385a23e540198f0900aa3da402b80011ef614ac01786eb1ada378473e804500c23a747ee938f21f60d2c7dc83e902b2551411f8dad1f0e0c4c699922680c300047bd852b005e1bac0a780890fb244dca28811e80ab00047bd86bf0a5600bc16a97491f761f6489b916928a246d47d98313249900ce7ca86eb04d600047bd8d6d02de461403b92c91ed24fcc19f82db1e8a00cc7c3923b1f4207f402a8e9d2dc6353c73e405580023dec295802f00aa053c6f0808b1cfa1f5c02287e7255e0092019cd6d00ee4fcc7a291851ed20b6c0b780011ef63e54295802f00fa09ac27b805b1bc2209c73e8e9d2d9a011403080890aaa1f641068638800b00047bd800526ba3d14019938f136233540368f871c22146416880e080673e540008f7b000a4d747a291851e121bac0198e11028e14442a48f8700ca13ec42d91372ab6047e7e48fb280673e540008f7b000a4d747a286bf0076461478486eb1ada015c295811f1d3a43ec1a583e905a200cc0ac80891b5a39f43ec83130186011411f8d16823f00047bd8f950a5601f4088814f023e05941688a6901c2140c7c3411f85a201867ca814f022200047bd852b00fa0552002c0011ef63da40308e11000a047c7ca96cd0a560b6c0aac16514c9047e00280611c223da49c782db1f2a00047bd852b02b233a2002c0611c223da413580011ef635b4288811f1f0e151403d929d1f423e549f983cd05b607f47a281551192056473e936b2dc601143eb8f0904461fc402b8005037505560008f7b1f7638447ca8e9d2d9a01549b58dad0fb20c4c89b9451249a3eca08fc0611c22016c7b48d6d05b6047c0398fdd27e63ee47a286db2a363e5208fcf6900c2384416d851101c3384402d80011ef600bcb6692a701110186135806d007e26c419f80e1253605bc27185110a9200940a281251f0e02f474e8061252613ea070c06d13620cfc37594f5095a35b49878f45007e3da413580011ef63c2498f8403072a009405e80e10a2215247ca8f8700ca047c74e80c31cfa0b3c464411f89f621743f5931a81c300fc135806d0dd653d41ca802508da26c42568d6d25024e64a25400181c2384487b8fab000249cc7aa4001863e000487b8fab24c23e840708e110a9e047c94d85e70c1e3c2402f8f4526ba3da41618926823f43dc7d580e11c22038e179835281c343dc7d5811f1e8a03841cf8f8681c3000487b8fab023e3d149ae8f691ada01342788f091ace3d54164805904c649847d081fd04d205f46b584cf0a4615e474e96e3000639f405e802927421f0c45593b90fb21f5c2f287e31036498c1e883cf02da4dec2b88f9502aa03840718485060611722bcc11f1e8a43dc7d58d6d000201342788f091ace3d549308fa10a464d747b482c903fa35240a693a5103d13c600090f71f5649847d0811f1e8a4d747b481fd00fa06ac111831f1f0e183c2f388bd1eaa0b9c16d8aec863f000487b8fab0a8243fa08fc00121ee3eac362804d023e4d847c3411f85a2000487b8fab24c23e84291805b09ee00b408f8f090bce07ccb98411f80be3d54135800121ee3eac9308fa100b613c42b8802d00fa01340b7918500ee3da40128d71017a1f643eb87e322d21f9c7ca85791d3a5b3418f811f0d1a18961b391b48af309acb718e7d1bd64d7a278c0010c4a3eea1a9c05f1e89052602f8f5481bf1b4c9ad4085a3e63d52000d1311d9a000474e83531f0e02147aa805f073e3d12042d3091c220534015805509e20e7c0248f451cfa0b4418e80bf010a047c19f8cd505d63da40a48d3510264ec2042c0bf00561fa43f587e322d21f6c06f8275030a02121a9cf9500023a7403086c51d9a054435e86e5102e0d4c2bc8f5500be27047a245798d8a15e21a9cecd00023a740308151102e1af43728e1102ca00ac28f8d7d1eaa0d4c4278f6905b60524b9a831f14521f64346821d22d22052427c2eb269920566b6881486a700040b28e111d3a05447668d6d1f4207e41a98a291e8a087c0278d66902f13dc6b685110a9e152c7088fa1005635f40fc8f55010e1f643eb9169237e13f427d868d0bce205603b918526ce3da47a282cf26651af60008f0e8af30bb49a3431f8a3e4ffa000cecd000201c4034807500e63c247088f871eaa017c7a2802b058a)))) (q (q (ReplayFast.packedGroup 6 0x3be64928655110617e447184cd09a64ba476688cd0c2618cc43e89150bbe02ac0be818d044a11044ba49258caa220c2fc84cd09a22494471893d0cce508c895946f12e6033c74ec9831a5b465c39488cf10de161a492c8830bf21f6c254899111bd220e2fc84cd09a623e4441895b25da508c30989ab090e47443d148838bf223e432a897b099a134caab89250c8202ac97488cd10fa177c0be85d9043e186469645f98bf23be4441895b24163a744f94801899a134c4004ef98bf2220c4ad84cd09a6184c32088011249220e32a85f912f6199c97686b10c2619048e3925713ea24941f389db0926361c40b93ba8bf3195426684d3099e1ee47f687771106520434586670c2618ec49e89672c6206ac2fc888510f21762441cfed0eee1ee432a94810d161994309863b1df206ac92b89831a9e5c8c4414ef99df2353a36bc7ff0dad3be626984cf10f2220c44288050bf21b5c5054801900233b2766c4cd09a647449744e9d899a13442df8d749a5b071c4fa47ef8ce208a426984d10c361fbc6964d77a7661b142ad46558caa35da498c42f2cc5195649895570ca934b64438d2c8cab24c432a975725da36b273ec721224d24c64988e9d0caa1a2c11486850cce39f42448dac9d3b195434586710d0a195c32c87b91c2227d2498c65512621a2a73ec4d309a2387641f956e9263387432a86850cce196432b920b08fa1e8c46887d11c2224c450589670dae346c48380cf1ceb02ac0b34e1d8452134c2688671107e231c42a4e11aa3e1ea49194deb8b9e1fa26f0c7890c1d36fe055815e9b6f140c7c04db58e46351a6d6c7b912b535de32a868a90034fd44004d758e4624ba6b8c4cd09a635b68e888549a9319c469a46558452184c31d86411a9224c433886549a93352443d8d6b8c26353e26684d30bb1352645c863b0c2613342698d490ce2176443e88cd10aa27d47f687b909561ddc43892e9081651cc4b34d498c2634d61148655899a134c26893f50ca934b626984cf035e17d268bc48b23dd0a7e1ec829e9a2b0c9c1d84d03958a2e045c889a38846268a67cd121167933ce26884d30fdd33a627b8774996b12246b94c1d8c5a4484a4b88d10c9a2bb6440857295d3105c20e84111621047e03a88d48023047c00849c583221b6a4e0c0430a9e4c9a4ddc0452c2606824c7c57d2321249e1ce89198e723d9a478c5650cd204f446ec22d1ff2198a464c48f299122f6676862d2ef122ae7bc9312912f5e4c6524861892a091a42ec4672205214e1618e1c909f213c0c4818d1585213e5bf818716251c5e38a8716904f1dac32b865d0b3e4dea412c15b2a59003e169827a800b003c002481d801e3dda34fc00f0d3d09be007826e902f003cb714815801e5cca3f8c00f2af91fae00796d08fd3003ca9847e7801e5da23f2c00f2ee91f7600797508fb7003cb8642ab801e0aaa3e1c00f1df11b6e0078cf881eb003c07a4003801e000a35ec00f1b7d1aee00792648d67003c47846a7801e4042346c00f2a9518e600792108bcb003c961457d801e54ba2bcc00f2a5513c600792e488bb003c46e43d3801e48921e8c00f1b6d0f3e00791d6873f003ca744353801e47a218fc00f131d0c7600786a685db003c962413d801e04f209ac00f02690b9e0078db485ab003ca5642cf801e5132164c00f15d109ae0078fde84d3003c3594025801e0092131c32d05210836120845f232106ee333940e82db124c3994011802239d20aac0f90cd204c4b6a414b8c56347a0a4c0f92929051e39190f8823f4cf4008857c81c7109c91640e18b8e5c5a05ed40b2241022e2488fbe810f1904342408583ea07c47034061854a58da02fc28926d9015e0b5805d000d015648987ba806b0e54a514005807e4a6c01281730c19000689880051eaa0d4c01a8e11000213247dd4001806a38440008fa124823c242a8805700be00147aa8f69080a0f4c1618c1c8003000402a8ecc800300042eb8f7a80ab017c02a405780ae017e01a8e11000a038c7aa40578a2201847a286c700ae4c747c34057800246aa01ac0051eaa00047bd80571ed200d428c852f1f0e3e8402f8f450d8e3fd201ac0011ef600d407080571ed200147aa935d06a500d60028f5506a6021478480571ed200147aa805900023dec017935d05e23b340f582c501161f5c40d89d31f763ee4ad98e8f1cfa00d47d9408580ae3da47d080051eaa48ec7c3808500c23d1436382f1058a274c7dc86e51d1e1c3c7d986bb1f2902167d0923b1f0e00149248f5480af00147aa805900023dec01782c9010a015c40f87dd10c235d40458fa103e23c2491d8086810b00048af8f7a80af00147aa80011ef600bc0428e9d00ae35dc7844057800a3d5402c82c900023dec017808500fa015c7c396cd01121f5c3f38f951d3a01847a2923b00f23e8405e80e18bae3b3205ec269000a3d54025816f004a02f41a1931a810b015c7c380051eaa16ac4e98fb880af01847a28269000a3d54164805900023dec01788971a22498c784833f079a021443187df00ae022c0448ecd03d20514025816f01c204f491140e1829a3a72042c0050109021e8f98f8680c30524002c0011ef600141768e1122be00047bd800505da384401782eb1ed20b9c7a282b900c21f648b4973d00fe3ecc189924d1f7501860308ecd00023dec00282ed1c22) (q (ReplayFast.packedGroup 6 0x108c4a9420d8fde23d410689af11f221a433689ab120216ec26684d10cee52f444e858311d926ae33684cd09a227f44f985bd0cee52f444e89ab0b0721ac24a94a70b0527f6336867b13ab44a444e486990d223e64d7853d099a1344b8f80cf11f2242c508886d0b7e160a47cc9af11f224044d2c5bb0ae923e647c85c70cda134c26889d5134a260a4ead71f099a58c425490cf04ba06ac0de80c31e1200940248da491f319b447c971e935f066429e89af032e133426984cf09a219b47a08d5d1aa24dfc6aa49a584523cda47cc5bd099a134406788f88bb706fc0e486da841b1fbc47a8d49041a05f426684d30bb621e444281990a7a26bc0cc8191032e05f42678dd5035626944b9c9c904b525864e491c6841b14f41068a111316275407880e512e625844fb49d58a7a13342698241092a26fc4bac5d9239e465a4b9c53d01e2039407b84f1137e5e041b189d4841b19b426984cf12e6523485a88870bea06ac1068f5512e925ce06780f101ca03dc4b984f12f0525ce26684d11d3a25ca436c86d10fa353a4b0c4f12c6123d63f7853d0cd223d407c90df0b12588c0c88d7513fa262c4b08d3493fb05f44fe89a49aeb5b544e4c129024600924d2c4d3292e25d247ac7ef134a459c7aa88f4934b272486091672c4626947aa89db1ad625d24d2cf5506f626926b5c4a906a527264fe89c899e7134c2678faa93fb08a44f8c66d139f13442698f40939314f48b389af9eaa27924b0c6690a7a19c44c591c70aca588cb62813c8fdf1fbc29e89370cda258430b892d1229258629e89370cda134c26785f51e122224114889f122a19dcafe85c711b1257609494da925b134c26882291e81116626984d10cf6116444d8455107d24a6690912088b3134c268826d08b23d0247cc6772056160a46fc06f2609220e29e85bb131521fe0be858890cb57f446f47ef8fde14f443f8865131521fe2f1853d09a613447aa864510fe35743368f4090ff14f44f2853d03fe57f448548658cda219433d48698a7a35c44fb4865a16a227230bc1ab24ad17e614c83e08b7306242f0453d91f214f42fc887f0b72259c30b88688b7323e429e85f91fea16e430bd4370c8d16e62dc887f10ca17e44ae971912c21c8c30b486990fe219429e868712cd16e647c87b90a7a17e42dc8a010d16184c47c8fed29021ddc333866512ba27f411389110ce225fcadc89ce8b731a2433289291106199c2dc868b0c2623e42db8fed0eee171448889010ce221a2494c53d0b6e282a2dcc22712c216e47ef491189a6133c67948fb8c8e1a2a29ec53d10ff3fd43098ecc90d356e44c148658f7223e229ec8830a7a21944b08dad2e3121969f288f890031994a40453d91f23fd4309853d0cce4ef478680cf02fa133426984d10bb621fc43785878e46161a29ec53d0bf216dc4ae453d90023fd430985f9099a133c268886511f6257446f8d4f10fe21a4437853d0b0601f4bd448fb91f217e42b8848f1eee13347b748659fea184c2fc84cd099e219443f8869122223ec4e489fc91f723e44008ff50c2617e426684cf28de272447d491190ca21fc4348ff50c2617e426684cf13922572432cd6b1fe920067fa863d0c2626bc4f888011222219449649119fea184c488887f1a9d244640089f111f23fd431e8613099a1344434886f1aea160c06780d7277a2442400c9f1135e23e47fa863d0c2617e426684d113fa24a44008d4f12ba21fc7fc93bc93e326bc0a285f90b8a273c4fe49af9fea184c76689af1fea18f430985f9122225744f888659aea219485ac87b1a9d27c62fc89af0b8a25724d7c8f90cca3c340be90c11fea184c26684d3099e176c43f887d10d223344f889c90bf255ac4d749f18bf255ac2e289ae91f33fd430984cd09a642d42ec887d119a220c2fc89f10b6e17144f988f925d21e8c4ad84750e6542d67fa8613110617e44f884cd09a6133c2ec887f10d227227fad0110d0a220c2fc89f10cce3fd44ad50118f721a2a7fcc86f019e160a7fac62f1d993f7e11382291f77237c4ad95b912793c2626984cf1e11220e441862f1ae13ee6a918708924b471c2d592b6910717e449289fd1106482a7d5c1b91b3a06a42fa4fa1a4a2482a7cad3050ee93e1eb1184b706a53dde8c593812df91f9624a880301d6091407e87e49eab133426991d1224133ce67993849aeb133426780830a7925361b7894c92d313bc27680092db1251e021806f0165185e26684d309a2185c2c089690bb1249649284cd09a23dda492c9250bf216dc4e7942306fa26ba492c5f9128e15c43918924928f0e1c46f837106fa2534a298946939f16dc2df88fa8fbb199c24a880301d6091407e84b70fb9272637f853a936b13342688d74924b0df41c38371124a272448089cf28a626d24e4c4cd09a216dc4974925939223eca2989ae8cab433486545f98bf219544928d710c3218cc4c389791ea92496afe89249eef11f47bb4f7b8cce1254401881704893dde391943f1b2d24962fc8387124925e642a95e92aae234c4ba8915109626144bc8f69871e10dc6a64f55927a06ec48a4f45882e59e2787c6570c15249632a88e3124a17e46b886330c3223644838685038e3be632b953a924b17e4441c6131ae117e64418ef90bf23c3c4928ecd0c3218cc4838cf511b13c3e77c95b911053c2667988870be9) (ReplayFast.packedGroup 6 0x2396a9a948d018613c23b1d53521be52340cc865701d613c48c8846702f615e2267c4a5087224ca00bc017099d13360c485dc8677124413f838f121d005e00b8a5706761f6c52187b9099a29e45068906899b4f4419dc01714ae12a4266864f15660cec52191c71192097409b8aaf0e4616ec3b1886b913a272a3b1c86b219a161489080cf15261794b8f433b802e295c19d914d2b4229e45068aae86772acc5439557145a242c26684890c9e0cec55787231b2e16ec468892f1102239219dc01714ae12a41a98101091a57a49a08a9302fa1104144933f06760f0439687628be712347df843305ce0a2c90e44cd802e295c2668ab30be6290c3ed8aa524ae471c7bd837d14f117ce2f984cf954a005c2678a568be717cc26693d1156517ce2f98a788a7b10bc13644cd802e295c29e8aa508fa5c8455795a1099914f600b8a570a7a23244a948d99cf222720b5c16b0f4514f6ba18a42802f005c46c866f156623d429e8a4291eb23643378ab3002e23d4552895706e2211454383830e8e29a4b0e8985153923d646c866f15661ee48a188f5150d255e244895691b3005c46c8ab312b614f629e93d11549256e00b8a4312b62a9424e8371150e258cbbb825292c752c4404495b802e1ee44ad9415150d256e47a8a4292af1ffc8668d972cd62aba47ac8f52aae28b247ac7b9002e12349f388f4927b4b7c34448d992ae2364543867313f623645438017091a22bc49e48d991b2255e52180172182254e8888aaf129b22743918e78920b046448a48d98946005c189890511b2432412982510236046448a893d913a444248ac7ff219a00c247ac4ab0f6629a419f84c525a23d5c14c8a9d087610cc51695d51525236646392e8802f29e447a88d927ca2acc337890b150e29e4392848711b2123c116824b2e4255ac6b98aaf11a217044408aab0cf64af43a385651b6616c46cf8f1122fe0bb421d801692170d9c53c4907ae322aba46cca7911b223d61be8aa491b3290c53c88d914f22834557866f156619948c7873d0e4a1e9c067962f1a31236652185f386ce2a1c2f98ab3107b1ee48a145f3a21e05ae4688881222100c6106848919d608ec6cb816b00624cea29ecd99152652bcbab8a2c8a775b0c47744cfa28a13361b88a8687af1b6ca5d420d8a7a18ac29e820d0cda13346b889f507ae133a106c20d0a7a089c4e744d388f65102267c53d0c56083441e84cd12f6133c4bc898689a312c43c48866899f083429e822713e1133625588d9041a14f411384cd09a613444858f410cda133c67a893d238e282c0988353120e171c29d8a0109ce3dba267c53d041a134c268822712163d0433688d9107a133c4c3853b12fe18fc6db453b8a7a133426786ff0b8217cc29d48d992162364106883d2aae245246cc53d2b7223d4106955711b124f629e820d0b7626d249bc789114124b60548160907b14f4337820d044e134c268883d11a24ba2488c6c50fd1242e315853c92031cf434f48ed8e424b52432c47b037219c469b483f893a40022c3c5cf137914f629e8587121607fc4f295e90419161eafe853d0b0e27dc4c5849d107e19c450a88652cf120fe10684d109a6089c41f88c70a7a161c42a89f68b0f0834244853d099a161c49b9461285255622c3c20d091214f426684d3268257a43d1817d13ca233422081ff10fa242c2ec86130c5e5e14503420d8a7a23b42c388ed0a7a083430c8a150c6624dc47e898b10ca364a2efc503259d161e4fb88ed0a7a12ac1068633126e161c88289e48b0f2404067853d11da25ac26684d12242177c467817d10de3c3433485871421240629e88ed041a18cc49b896b291a5c7c4f2817d0bbd03fe0519377012e0092076c0ed01fe009247cc50d0c1509be25b826e91db18ac10645df899a134c89091cf0bbd220e20689b28b030664714948d0db6072c048821e88ab1254a09420d88aa08342c0486d887a35322c1c7890b0650ba432c53d0816105c211842f13da2794aa689368b07169430845818a7a160450a8d7113ea12ac2c1898704ba353c7aa887d13c223341e7879f0e46282a2c0c8650b0623e42c095fd099a134492b91c710da033c06182d501fe03f44808d2d11d921b68e3925703a204f4436971f0482124c44148e38852249a441cd711eaa276a436c4cd099e01340ce873920aa180482145818b0235c44bd458191c61334268946f1306220c391886d0b0123e647a886487af0f5c29e87ba87af133c1eb48f59a9e21ec44e896287af0f5c92b4869896e1e24a6c48678f761eca432c53d1a9e21f4466956b0f3e26fc39190c114211fbe2e881d1032a4bfa2f9c67f10ce227a22ac53d12d6115449e85838cde24b222ac86508aa256c8e381411299116623e971488ab092c5f89257097208344b3853d12d6133c7dd85c72296244c30186071f010f5e47986030c0e41da106c53d09a6133c106896b0cda0f5c49e9257035617d422c888708aa50921ebc20d07ae256c25582290a7a25ac33687ef09a6134422c81ab0372255c21d8911107e1ddc46393512242254a22cc20d0a7a25ac3368f0887af083429e896b0cda0f5c67989570962127426984cf2d1e19ec22c81ab1136102c44285f30eee160a1ebc20d127a083429e896b096e19b426984cf08b219ec205889b110a17cc2fa877703560f5c4ab8583a6a2))) (q (q (ReplayFast.packedGroup 6 0x35d404c85032a3e4ecc488855a8f5f280c116849504fa23f431f8b0f2a761744281860f2c721eba0cbc49512f247e40cb82488f5f54ec2e785030c1e566c8d787af0fd211cc8ef8d76961f18ac5874a038ce643045548a02873f0e7c8ee4b0f84fa23f47fa8673035627ec5878a511ce2293a587d68f093a128c54049c39c5a0b14801427da0ee19cc8818e830c9614449238ff50c56430424a85e30f7635547858b0f1f12019427d885b22d2441c3c0827d0fce1fa485b427d873a0c4c35a828b1e8e09f44e1802d1efa153470951078ce608b44338611092e195c32e8d1f0222532a881d07724ad43feb2f8a26a1f710bcb2e50f79436585c52750f186720cdc02591f8a0ef3a0c3018ff50c5606ac24a90f1218219cc83b8866a1e33a0c301867321a312dc43350b5a1821f4a83bc4972d1e3552741c6730c561eec7d147d395523e2a1cfc66902061f4a0ebc1d7073d2c3e8cd8e8315d33f2c5748b0ea07f076c0e98024a07710745ee502b8002180c7854e83a3363a0a802c7bb1f793fe613f90c29feb19cc3dd85c71f2d2c3e2178423161d3f7e7ee8f369f972ba458d842919213eee1b98b049837107460d4fab8c6e28aa7bdd77f081a288a7bbc41314493d5639c90a69aeb12540cc8e291ae93d0642a8a509e6f0e3c2044f098e5a1cac1344e9d9d3a00922acd5e325e21562768c30506653b36a6889d9232640ea73cc0eb1cf13aa6927860a983b062460e4e9da3f24c8273cc0fd05a9375632c80cc9b6f0c146db476b8b9e1daa6dcd24f0c2136de24a94ea8b6b16d43054dad888609fc04b94c29b4b11dcb104d51839635426bac24912f303ac4bc4861892a195c2e88861048a03f40d24d7388d209748fc4d718c7e4e326b5d42d2952244a4a1c73b12853576a918fc89aab29546a7c62b1a9d35460e080249a9f16ec391879f119a233c468887d10de220433b864f0c9a1614a3c946c9a93109c38093d69a6f109c38093d89a6b47e423949cb86660cdc36093cc93431934a4b47ef881e26821e9c7ef2a6a0f4c0ebc13d03ae0b548fc89ca93a312544e84d2d802a00240d24cdf8c5618cc59a4c838c563e2a620d55f28d5303e317879c953b10bc2118b16903f005428747c58f8a207a52bc62b1b7125fe4ca826892f303f401244cd8c66133234ac6fb0d29254e0c4946c86ef08bc21a827f071e3efc6b494432a1a0c1c0ca802482f3005c0bc837712a625fc4bc8a0b888a1ee405d497f86fe337a4a9c37727a2254c1bb8179002e0e1c4bf8a0b1726589454e4a0b860a2a4c1648015054a12d4176835492ff0e1c1c28c2692a7320c00b486b871a1044ae7437782f2005c696886b12a6129c4bf8c6b06ee30d422289331b162e824bfcd2d002e05e44358953094e25e422289330b8e295a4bcc38506fe30124a9c37306fe3102435cd2d02f2005c4358373191e12341c294a1186921ae4bc8d2d02f2005c4a99145291612342e3886a92a725e46968179002e303c505895312fd303e552897f86e60e14607497982f234b400b897912fe136c543c48d150d25e60bc8d2d13da35ac26d848d12f22a1ea508a69860a29a24bcc0172182171c4bc866f0cfa226c44e90c9219a2a1c391879e87eb0fd43b395929a5b005c4fd8c82826b12cc549813499e706f48c84cdf870e3172641c373070e320a645d34b2192226c337977a95671a6c9774aafa79656d2555c38d2b9d2a962469106953b331433284b50e8e4af4967928700ea1bcc28792e92bd2234464e87d1268a346c176897b019e139c8d84353896e0d4c549c4952a7d2a1e5fa934b191503b6076912c94af005c8a28a570cde2f046c58b4694af19f4b618a5694f319bc50a497b8aca4af4a43866290d725ec457886a92f72d1c8a4897a94d31d1c4ac890c94af03845b44a43acee19f2516c701084e1e724a9c5c7145a19bc36c867d113a4334a01827f12a528b643590cd2806442413f8bd8942b121c0b54a1183320882505cb770db22d1a503c7230e4a319a4f6c19701fa5c7a4edd40310890f661ec8000939f05ec01247e58cce1f92106c2e711e5015e1068056800f08340034695841a1a523e2c20d0f891f0610687c082f3276c0bc49af893a126c5e748f5892a23d20bcc9ab02f22c9c41e8179135e005a0bcc17913da273a500c6ff0f3527de08082ec93eb3464a22916293e71c8c754401180224cf24f6d5571356005c3dc837322862dda4e7c1792aae2e4a0bcc17927ca26aa0bcc9ab139e27b44fa85650cce08b44f98633119a1f347e58747257a367c3318db3250e1ddc176879902ee05e4205843119be309a4fac7210e4a530462e49f3a2421e9464e8487265e317408191dd298204e48b185e5288a04fc4f8c5070ee927b66628723002e16fc4f2cf8f00c63e4a4e7c9cf002d278639c8f9293b70e1c00b49cf86e6320a4e5c56d200926fe9a2835103c526ae4d58b35002e191431981ff136b1ce47cf49af86e62c2a4d5c0170c5619142e38f8a931f0dcc00b498b887e36124c3cfe52759260e241972092ff0dcc647497ba2422e0a4bcc373179d25ae151903f022249fa403d34b0b8e201a4b3c6372dfd256e2a385b292af5dbc4774953a24231d2487c63327b24ba2485d499055e01dc768490791425b7c49f4135aeb246440de813491eb199c9dd8245008a12bc4c780c3219d) (ReplayFast.packedGroup 6 0x38147a58f6f1efe14648ea52538b96525a80dc2df058a406a688d2531a213b7e7298f2503d63b7a744c7552125054e72c81531d114a166a89644a50347e4199527f8d920f228cfd19f242e0cca939c55726f60bea280c6e30a0144ce255869e920312ac480511787de539a3dec48d0f79004e00990c3905202fa153c305222e541415390c305d9004e0099273017e04848995273817e004c5439132a4cb1c846ed5133817e004c6c1c4a7060a1234afd9209257a1d1c53487810f0a2434975976d05c6360c76887211e12014c239964d274600348fe8245112a1964a8f86731552192c8994e6787620cca55bc789127d270e9748ab68d1f07c478f40cb8d82576a063c46d02f647e2009c0c71386004c05f80cb0d1e01a42468cf5014a477c90b9521066622d4a0d468f9386032c03480c7017e123433988250162591cb51803f066e0ccc2548eaf08da0c2426083c90d921f9c2c785a28197031c4e180cb00261444281868f0b8e38141628f4a8d1f171c7bf8f4b06e61a3a065d49929c6032a4e1c0130a06031c4e1863f0e3e4984035952d1ccd498628191d6a4bb195c30852498a06156c9d9952325093abe2548cf529c6112c26040cb99aa3f7403980ca802702fc06380132492171c063801324b21c447c689df0dfe3aba92ccfdd2d2d063e3a78f90802702fc24680c70e3e02e4733803d016a004c035806f0eea4784a2a818f2c013abe1b98c0c829b3abc0a68e2ca4934d8c67a80b8a48f1e3c000523d817e48de2469550a44b02cc03791d6a43f0a04a8040c7817e12340639550a42309fc8f9cd6921e947b668d8aba9a8b09fc6a251e9a2422db22c1c5af2606160a8ebc5b326061fda8a4c50323c142d62aa855b00921c1c27a403583a600d27bbc2831eed270e2d985af0f524a320ebc2fd22920bda063c9c3017e111433980c70c9612f424681d71127026c05382ef020e485c8ef833283af02fc2228673018e192c28189c303ae12f421f8439091a055c85a92232a86485c2ef80730f52184432b865f0ed20cac193946b2e3a224c17d50b582ae1114339864b0a0612f4246822f232207440838603050201242ab87050e0e42d419a84732c9a44ae35488a4a16b10fc23683090ed709a439c876a83af10fc2228861097a10e42818fe72322075c73c80a702ad3f9e9118d550c223c343d49204938702fc2228673018e192c21f848d1cce1c7c053854713865e342d7856d2c01270e43088b18b66478412292190fef1ea43084629a4725e3c8eb44e985060bea083d19103a204f2063c0bf088a10fc3fb8629097a10e427480c72446140c9fd87a90c1d031e05f843f0872123438f809b014e031c32f85d123f21da2063c71f014e399c339978d0cd6041c8fd80c689d312345f8919103a213a405382ef1ae60b54061833289d32fc4246815701861aec9d98281020213a2314c6292255075e8c881d103ad1fde05f8439097a10fc22288610fee270c91987a90b8e3e447f38f4a8fef22c48a087f69fcf0ae428885031fce3dfa4e1d0b50c5318dc31442dbabce0ce2161c9c305b60b0a8f3cf99058e3d328ebd61303b9474e3648e82a357142ca7b45998cbe16628bcc043240144ce3e98f6f0bae3b0287bc305091a507489350c3ac3209a20f2c1e51be237fc0fd8e06a11f2fc405f44e9809213a47414ea38d2e3a8a844c65f0ed13fd62d597949e8f3a7c843874f211d3a7e3a587552111206611888189d074f3c19b4e7f84fe487487a462986e618a2157d141293250b415794a925a518a63148b069bdb51148b042c38586387a6b7ced91c9207ac78f4d55ac865a8c0d24ced86721b341994a03a2f23c223b4c76908e5252e0128979019916662e7876926ae09a22cbd11d0f4113e629c852d1c6109f6b61867a817f02fc13e86731fea28f427c848902d619bc8d58a5089f302fc13e8a3d154616ec8af43c38ae644cc67640bfa34e450c05f42778cae166205fc673234e09dc7418613070e466c8d591d1017e0444a6b8f45149d02fe13b8e83017e17fc3ba40bfa34e3a7c741838704ee19cc6b7919b1d3a46ac27c863f0aca15c4248831310ce1ec423384690e82280c7a383c321864d647848fad23421ae42cb91e11cfe450405f891d1295280e714828b05121fa450185cf0a1a072c30844f98c2619cc32590f72f1a0444a6b42779d06355474e83871d0619cc8d3902b0a22491c7c484f910b645a413b919b1bd909de1ce8313057209fc7a3827700fe1ae47be854b1f59474624c849b14fd46fe91c919c9eef0c241344ded889a3dacb348f771bd946d63f387b0a3271ea48c951b18ce627ea8d7c64d222146b63a087e91d4f3c2475351aba38e04dc8d5810105aa495a8d5d1c724ae04dc16a84b70f76219c08787850f021fa478492e2a32726543f3515fa5d218ac4fc51498d8e1c22587c673161d44de0d18dcf1d9d44c63168ad6a257068c7618f8b0b86213a883c66f0cf5440e2e0867ea0ef16949b7502b95523e5a6aac63f1aa9400e9b883369d3b469cb054de1846255e26bbc043009a087a6bac1cd1bc1355655491a71f2d13e62f184f909f61b7c032902a961f192c0d1862b1b9e3b0a501ce9d01de009213ec27d09621e2433988669223156c2aa86c509e923de18288f68f5f1274af7427d84fa280c31f87af161e54ec32b865d0b9e)) (q (ReplayFast.packedGroup 6 0xc45c08933099e36827facc731a7a2dd23fbc5bb0fed35560098d55143d3fce06c96ac929b123c6a747f78c56253433f4347868e04443fb4e698c6a44c26d0ce6919aa445a35cc6b90a4a36823fbc3430fed0d167c883451e9539fe13f82cf282e474c73f4fe789561e24a178ab708664d4475fc74125913a5e33990969cd30d0c7a5495f8dfe0d1c3ad47d38fa639a474b8ebf2eaa257a7f0c5c117dd257e7348b0906e21f4a0f6c1ed12bd252e8fc894a86ef12441bb4865894221921ebc00d07ad22ae10788aa84c71b341314e698ae239a274fc7571d3d2406480918c942311045084f558922515a4e8c44313a116e631985b8801f1ae40074d17894a345a1f3c61b07cd0fce1f996329e9b004c0bc4f498a864cb24a3c543128d209603488249e8b0c1447f40339a0a00ca733d2eb060a129cb78848d1ccd25de23d8976941f07a450742ab89220aaa643c371190d3b2624d849918f52cae2e08b2a9d7f126c24e8bcc9d6719bc7594ebb802629da3a2c637085e12743a24eb388fa14f631b853c93ab11ec13647d39d2e1f4c33984d113aa16ec5f48967195d3a5e3e995fd0026171caa34e698b761f4a4eac9d50fa5360eb478d1f0356044493049d58b762c92492c47b217a07b4a8545838a06160a3e9cd830fa619bc4ea867c8fa7360c3e98e6915b224945e64e699b061f4c7348acf08fa236c6cb4e699b061f4c492849b0ce613447a28ad2924b126c4924d838ce613446c1866f0cfa226c8648e651cd134d6337867d11364324734889d219a34d48cc8e8da32e3142734cb25233232ba732c66f1bab253433e4d838fa62fa456a8d7d8e46355646c9700961f0d9c57b4aa986ce2eea3fbc1651f223f847a547d38ce6134458795fd00261f4c3fb91d115512c3e1b887d3961e3204afe8013150230ec3e98a43232e1ca432793d49a6b2c945218af6961f57f400987f72a912aa65368a2108f222fa4ccd317170d249623e88bf8c6e10bc45f48f99b6a2aea458c37d16b90b5616a919091470b3c87a4653881e0e340c48652912712546a748618926067412047f780261fb61c3837306fe30ea3e9cc3b01b232022b7d0cf08d23754b6a430f8ade0c3a3b5c4b71e921eda3a2c47d04d902fe253830511f2182c7fa8744802702fc009876b024202fc0098a870ed51da63b486628f87014c93296f08ed702fc6c180128de343142198629887e29a214fd141053e182a177c6e90c110a0e683909a80a3405c15d8ff2802702fc1778051091a004c7ed8d6a80270bbc378863f017e004c0288cf5050612ac31586288de302fc009805105de33d414184ab091a1c4431584c123ce086c4ef4283891a0a0c5238a330dc3122436fc66f02d50bbe17790c2855f0abc66a92d107da18422ccd0091e710bbe02882ef19aa004c05f8d6b285e1e2437892c90fee228439c88610b311ad67a682c51c0d0e267c682c71e950bbe05f84ab00a2004c246862b05de13041c480b90c5248d48de964700d201ac93046299e9a479c15d9523273e3cea1c4c0bf09561234028801305de277ca91870b0d8e1b0c7a142ef943a555c5198283a182353c53341d1835624da083d6391a69014602880bf27ce02fc02881070026521489b410783a202fc02895f12c8608b4a42848d2bf2004c25587b30f6a1cf43f696390fce11cc14191df05f61c1c083429fa2825aca0e8c0bf00a202ec02881d1017e5214281851100260c4c25587b50e7a44cc35a828305721ce47ff8eb320fe36849888e6505d240720e8c051017e004c05d93e7087e0bbc028902a820f5b24339864b1ea9014605f848d28b20e2431480bf091a48dc25e8893020e02fc31483892182144415c8013097a111421f80512d46590c91185df0a0647dc7f187a9053d014605f843f088a43048c881d1027a040414084e703460142314c1072f1a0e222cccdcf03463b2a1c4d23d020e02fc0098445087e0bbe8608b0e820f02fc2469459020d0a7e6e780011d7e3ad44518eba820f48f408380bf091a0e24177829f00d2467a14fc38905d20a7c05f843f088a041c2cc9261013602fc00991530a06144415c91491e1a373c36f4599ab5a48921c4c0bf088a041c009848d071247542cc807305c6467a2ccc445087e488c6aa85030a2212f415c848d24e60bc438387050c5216643088fe70f52550c6e78ec91be23afc4cc8e688c5338147bf8f4b2dde35f21c4c62924c20e2236fce8d1d7e4c4475d4629817e123400982b9020e111421f829f0712140c288939326061ea400088b1243218a46e78df11d7e39a436f802923b10e2605f844523a90a7e05f81070572004c25c96a305020a7c05382e9007a010c5548f4b1cee3dbc79c8e9706860e2214fc0bf088a041c91c96a324c202fc222810724720a04b51801306265b2455487d31c0a3bf479c91d72282142c2ff82fb1e961c2400086e10d6a0a7a083d4e3017e12a424684c1211e02fc2548107017e123484784a92322074412e876b0f86004c2f180270502487c1998049095208bc925892508e60bec38393c92c9947660d18dcf1be2476475f51d5802619ccb6490978c961f4a3b5c0bf095246440e88d7319ea11b4184843f0026492c3b580a7007a425c554971f1b9e3b023b5c281004e02fc2548013091a178c17d95231396012449287070fce1daa492caa9124a) (ReplayFast.packedGroup 6 0x1ffc357978711fe11447fa919f0476033cab587a51cfa046a8cfcd7d226d14ee0bc8b9d0a764666adc8bf4a26f24a45c05133808a5baa4fec62113f944c63f69546a22f0df45da5017892a03dc80b50fda8a61d1c523961d149d26fe25b822f137d11e633684788cab195442250cf80fa0bf236bc6d71139430e2468e2108663a8285ec03102f142de0409554a12f0d3c7ef508f836206bc527496b895625acadd4a578ce6295a83fc13305460d72815c66d0c4219ec44d888503621df48755017a4ae471c7bc826b048135f62dd8d7c937f0c1409789bf04b518a631490c49fc312ac24880310ce603dc49982410c5619141dd8f9e9fbf56646de4fab80623eaa710c27f0922368c18384b1071e08bc9ab828b05120b9c2be8dbd1fbe096a2f9c4b109220e3c1168473060e4d5c219950d0be63884450807722ed3eae7d58fe0a01315f492b4fab8c4219cc7d54fe18ce6337c7d5c64513693aee37689869d370c2c2b94e69871e10d413f95730781399607b84952a6a09044ae819523f2368a154c0f7086a09fc87a8d69060e179404982a928913756236846307893686bb0823a924b06c449242ad855a2432140c339066e11b418382810afa100a6c1c20b232126feac289be9aab04bcac3978099df04b404a8160965712a407b971f17e24644091800315af00fc0b34999825a360a47fc4a32f0d1ff61be8afa8ed7126424e8be0861b0c2c47f426dadfe32ba0f6c47b0cde12743fe867b04da07b4b474031806219cc4fd82f985f21dac0188999002628ac57d80e10cde0c3456c49998ed62b5c17c803113322caa56bc2f90ed63aec57d803127d22b643379716924b020420c82048ed700c48a2892500260be43b58bbf120629523b5c92515ae171c337892500260be4b80889b2192405c3b54ad785f200c47d596ff2bf62a6a3b5c0e10ed524960188925094e24cc099816506ba4b6495e4925806204cc17c89250e8e48248048bbf1fc233ba492c031026618dc17c866f0cf6227486696ff006257ec5c59209221e3152420c7d311dd1dae5df919918a91abe5a28d3d17ad0dee357867e8237046c5b3430d8e8e05043b54285850a0bfa17cc031228a0c346aa884115aa0be40098a1b06f62b3223cc47d2e410be61868d5510822b540189453159a11e449295fb257a1d1c8048ad30eee2b5c24c841705f125360568166908335541868841143658944a648419aaa0c340188ebb159a1c9c2dd956b108203744a6c94d156921064688925108133beab588d1110233ba6c1c09502c935562dd8e649a6b2bdc1bc8ae69487116457a49b7887e56ea186c30d0b7a35f2186c9b7061a004c2dd9701113a4334b5b49b7936e19bc2de8dd4936f16ec186866f1486004cbcb8d548ae712b48f7430d806215cc1868d82924b2664734430d914e212c44d8831061a405c2b980310266514c95e8777124a0d7420a95cb052e114cb38492586fa2ee2449c30512110c361868573124a18dc6d0889d219a465c4498bba91b3049409580248ae719bc2b9889d219a432c80b85bb061a34d44928031092a03dc87e872111b11ff623d89b71d36542c3fe81f52ea526de85e847b1d3607eca854925861a00c475d9017124a26dc6c1501d96820df459c4d838b7633be09987470cfe4e4c73449b7913a229c3ff884b2d560df459c898517712496337892519dd26663a39008924b19bc44d889d114e43243ff884b0c6e46644cc89b706fa24945b04955860a255236ac03d016d16d6509842524590c366c190170062129c4998673061a10fc09992bd0e8e0d743c29009253a4e2432585b4861b00c46c19017094e05c434c893308961ce409992bd0e8e0d7418687e720120b8c17582e90daa4e040ae5017abf600c20b8c48f045a0c1407b8fff11ee24243fb971f02e20a040d2500982664e4a7ffc0f71ccd3aeea2980309cff10cc8624d838062514c31b8d831b4316ec33f4d839136227486490cd232e44846da8b3916be19bc8cc93c716c12fbe2dd94bc95d7058c0b2803d02192ade9ec912090832204420947a93f312fc23949eb835649aa4eec09f05f51fde24780f7121257b4b8f4347869e42dc6e140318fee00c40098347187e2a1458489038b8e240a3e9c89d219a55aa2c1c5c713f255aa1a3c7f700620dcc1b38eba823734f462540318fee1f4cadc8031179a19bc58486372dfe19ec63d889d219a55ac8908c3f18e6123455b8fe7086624dc154827f287239fa018c0310fee1f4cadc84ab15b2046c28183470b0630745eb848b2aae2d1411689dd2f324524902915522a611cc12080f7069d27766858367177d160eadc834717c2107428184ab183a555c5eb8b45091608b42c18127025a17943598241240a03c407b8e9323c5160e116848b0a0612ac9c9914923ae342c1238f0d1ed63a4c1d44347ab7212ac60e8bd7218e3f9a08dc7f70fa656e456c863717de3f8437f9701113a227c86687cd22422f5c9e38be1083a1e72018c62b0cde19ec44f87cd113a433408d87f70fa612ac0189121162a431cb7b8aea823718dcb7f80318cde19ec44e90cd0ffe5abc0d5966f0236046408884a3028a1fdc3e9956b068e17042c189eb196612ac0188d83227e2e2a2c1d0cd2242160c49b8ca0868f0d1c86691212ad61ffc0d58111028a1fdc3e98673094a160c3c488a113ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x816255848d0982102c18288f71cce0ccc1c591131631036e00393d10d32036c3dc8d8915f5036e00393d10d321ee46e340d39d0611b493f406183c22542003c00700c20dc44fd8b0c80c3001c03080db040a034cb168ad881a71ff4a118ac51b322c540698491115e0aac422840b2cc508163fe9423158a2c7423e955d2e29036e003806101b6081411c826f04d90c861be8af084df4fa41be8acc8473514c1b8962d159d08160308205047209b61be837115e108e61be838320fe2b7a102d42328a6127423e8d9711a2234c1b883830fa2212c55d8ae1047212ec6cc817d0816349458040db800e018423e8d9711a2234c3e8884b06e2036c1029715160508169f48ad32b960df42099221159a2b2c248827f28463b449d38ab481b7234c425837111a21f4423e837d0706598c20580db16062bc41028ae11b4a2aec8f68b010472033c13f817d23e5036e469884b148611f4469884b2cc623443e89423060a105c5748abf1b422b92069c3711611018603083871455018623e8d9711a21f441b8806101a606cc06d8acf14424e7447a8aba83670e1c1be8a1e81b701841c3914d1435034e1b880d306fa06cc06d81b5870e28820d9c387143d036e23e8d9711a6212c39183050fca11f41c38383144a286450e95cb1ef65d843d340d3870e286a030c47d1b2e234c425837106fa598c1c38a1f081628844f78a250556108c511400796522c940308ac12c4a289c00395fd15a9001e5928db5119e1f3c46390c90e461e9c0679625144e283457b9453160a128c00380d30b6e2c8c1b68ae7015a05840888253049a19c40d58b270f121db2069c4a306da2b9c06d8b270ce2034c12940dba85e1cec3ad86f90dfe2c8c31d826c800f2c94b128a270e4636d44638a0d15ee514c58284a321921e9c0678b1b1b3a2c9c00385b7164618ec28180db015a05849d9855b02221b1412681ab27f637aca9d40db960a0db457340079b6a231c8648b1b2c4a289c25188cf0f9e233441587230f4e033c5068af70912248c1b68ae704de001c069c11112be5cac0b040078f4e034c06d8253049a193c0d981b5125e001c40893b684df2c6c79c827f16223f2cb0f426d815a5832030cb2500c2508c57b9197118e57f456a826d163609bc83f8d3484db4324a118af71b3a2c9c136826f86ce2c12136c6670e8e4af43428133098d01865928a2704da2bdc0308fbb092a08b447b8395070a2b9c7a28db705d909b61bf8a2680c301843ee8ad480c3289c7dd8b1b0942125411684b511ee0e2c13688310e8e4af43bb8061070a2b9a030c139060a12541168db700c20d5c8f182971f960f72136c723118e1e7a102cb0d28462bc208dc5c7153500666be811b0ce600c40f689ab003240ac43040199f56122c2558673006207b44d58621023635f41368205238e495c74b825d0c8a37747bc80030a2254f49b6971f12ca0c9c863832b07923cecb248f9b24025d1c00c8f70840b19cc01881ed135635f408d8fab04de06c4bb3889f0f9a1fe444d88310c420c8452089250efa1074b308b5707c2081437c843f052e433a190c1ed0ce600c4b8989aa84df5d9c44e90cd25d22e2a136c673006207b44d5811b1afa09bc310866d2dfe09b2137c3770c422f8447f88ef29aa31ec44e8111219a4824190426d86ee2f843be841d21d6222c43841ed9f56046c6be803103da09bc29d826d096e405c92b91c727d209746ee8f792a7a0c4684b83108a7732e4b0b8cc484df07b47d5811b1afa00c43398fe10c6e19144ab9767113a433419081b11dfe07846ee8f79238e4fa413789c902ea14ea190d56b18a907b608d8d7d00620c840f6902b1afa046c19080311f5607b41369767113a43343ff86210cda32bc5c5960f085e275476489ff137e3152136c6210cda09b423e876b0a7907b63398cb9173a3314244977f03da107424c8847096e43e445f87cd10ce1ddc3a99660864356e40188d7d0236255cbb3889d219a188419096ff25d22d12190d767113a43343ff8be11716351c47f8d1b0e4231ec0679127064231524abccb90c6e5bfc8cc4861995e0e1c54d47458efa438229dc4b7045e123cb8f847306223a4c7ef4377836206bc5f0426d84da2fa208dc37702361d147d5803110c227f40bc437782361d147d5803112ae21840bc9767113a43346be8aa30a760ddc1c28c2490c3495c4ae91c7039e1b6c43089c8979b171c54249578e8a046c11691c7091e3eac1c784331a2e032480495b110c11d166538957023608b46be80310e8a2fd45f49767113a4334ab58371177e0d445e647458cde329c6be80310e8a34f6bc3845102d51d163a28cc4994f046c4ab84b1086624ca60ad6d32b4a077a4abc0311afa255c357978708a22f5a4b5c43912d52f5e336816a92af2fd44ab8ca68d5f24a45eb4281830e06245c041ed998a07b45fa411b9afa00c408d82812ece226c44e90c9219a1abc5c896e1168a08bc89b956b06e22d9c1a88b748d5f00c46be9713050114eeab58c5a8503555c5ce411b9afa00c429d9767113a21ec866811b050252c4ab58b67218605f48774281823600c46be853b2ece227486687ff096244dc69e8d1b1a8e033c39092fd091a449c7fa836d182a10e4140833928061e0c3c38f76823700c46be853b02365c4c5a288ff1cfe2dd208dc0311afa14ecbb3889d219a) (q (ReplayFast.packedGroup 6 0xadc47e81790ec6043c51e90d70d69043e47e81790c3e19cc24884b7045e1eec433810f0e82261c236815329be10dc353966682a712dc117849110ce043c3a0898708da3f5c89d91c70d4e599c1e493972c9634540a946b5952e1df430b86b492fb0adc25b9105226123ce25b849321ae23ca15bd5fd056d1e6e38084e28d6b25f497445f996c62e4c188cd212ad50ade25b86731cce122c188801324ae097486381ab1b5e1ad400b8f11143a1c0427182b71449138e3be841b0bf220e43cd42b788663884861895f0dce191427182b71fd11ad67a686b52186270e0be8e8c8d6b3d346d7857d096e431c92b80132496592433684b7218e19cc322862b0cf6227486686b5138515f68e38137096e431c12e92570026122c33995350bca05e4a9986450c56252c2e3953d0afa5c7c336840b0cee492c193889f1c2a1f344f18ae49b5f0dcc2458ea7096e36bc00c4ea79e9a5d9c44e887b1d4e55cc8614ea79e9a5d9c44d88850c4219b4b898a3b1d2f17342fb4e8d8cda18ac73fc67b113a21ec8774e7d883650ea739c43f078917de0d8877d0bed0c46733837306220d9c50f431186220d9c7394311a38e04dc25b825d09160be42f2894b08660c4273dc5c722bd39ceaab8a349ccf44c40098a578ce6295a717c5c12e2d38967468cae939b55ac50f494b895224ca17cd4c905f115e62de85748adf57f471243d7882e38ba0e1c13113225e0c22f81bd03861b6c1eb856f0af1115622a8d0b1526064432c894a8c5b18b430a8b0a862312dc12e92571ef24db48e384932ce60c449634869896e2734a1788690f12076479b84351fb938f675382689b7f1dd407a92871b7e4c12712ce250026352c0bc4e3588fa05aa719cf4d14dd38be3be8e7a9c4b12e48984e1d91fa05e270cc61f02f123ce43387bb2b3223ca52bc7bb14ad264e2b28992862308bc695831108e514f61d083a304e205f417f853d044937ae86d883913c51d363a683569b831ca406e922b232d273e04e8215139d3686a25815f9606057a166c6691a150afe15f8e191fee0b347e345b389f23682160c0730b65079e006800903cd0afe15f82c105b2389215fd019057e397a27ccdc109f207126e0c5270a6614d471a4db79f36382c0fc8ec69b5b3b0c75a81f31be1369672590650a4238f26d0ce331c912c3e5878bc29b1b01e40ef4d89814202540124d6982de47aa6b1c0f31b8135563f983fe93ff11a4184869e926b24d44ff4b3383d22cca69fc6e90b6534d6110821d0156190a662c1c9037e0b3a308cd510c210c6610e80a92b1d0c5e6f080f4862b0c5c18c83151ce63d8c2c88f32994f0dd41b18c1098f730641c68c228dcf10cc1c796b50e1634fc373893e97c318cc3ce4b9d82665a6a3eac0a921b116160b3858501e9114e22987d491cf06b420e88e69667189c66f4b0f84e62eca417cd7f105e290a500c62314012afe099959e84cf108c13344f1abfa2f6a1c9c4f1013a2afa0d4d54f03523f6209dc0ab02750d6e236839306b527be4ae821c91e708bc8e384b711e6043c6e18eba92e710dc4f7412f860a04ba4a5c9c912e6070c4a548a38886228a581c12d00492b862ed821c9147228c0c98f5495bf42d40b34ac58266378a278c9912f0611a40de81c309e20b3ca254abfaf0604c40de81c3059e0572521c4812bed267617f899d05ed28ae11e94291afd27fe614836d1909260618493c0925b21f46bf44b3888642e2097d781130212cc09781bd03863554167892c93ab0a8c9bb8f45087a27524fec091004927be1c7939493ab04ac092979b004926fe3be954f0c322214a2e48a3860a228a4cec6eb133a455a48dc18d123526764cc870892bf12c48bb93511d7e1eda426c831109925760c9819b0049228e6d688a292af1f9c2c3495184fe110c8f9493587060dc4608492f860e512a492c63f2b35219620b886491eb173430c898c84cf10b460c426584ca099c41d48bf9fda1ee4301868a915f2ad40dc8abe911735fca1493ea90c3140c90286b0905b12242438ab89023120c2448abc8ffb173470e47e5851200923e4c2cf2602059a3bcc63b0aa51db6358863b0cae1964708868a8ed716dc37f875a8d2b1734416464f86e22c3a2c2c12d2999158608f85b08a7b184c4ce453bae963fe2270c27f21ea5a846b441958926361c0ca86db048d131e1808413894e04ccbc443dd85ce1eda1d6c38f07910cae09587471b1909be31d93b284db1d447d34205875a56d20e2d049210214bc72541b5ad7a40f471741719582063458840e381c6284a06dc0db036a2c1206dc37106e6289a003c00701b62ccc0b8869915fe1c8c5068ac9232e233441588c70956358c247848709820dfc1b38379081628bc5868aef099e4fa4bb68b2115ba2c641c684a108b620ea0b8c0db166605c451781ff16325824467886f119a1f3441584830b7e0814003848d06261c8c49a84ab070a2bbc26084cf08162c84a1a838d02fa0e84b8f80cf038a161427085d700fe15843ce87790f921a520b8c205000e123407b824102fa036c0b88b0d095624cc205836d15de133c8638b21286a2c6211cc7391f61081606d8b33000e2b24b128a2f040a56e456e420589121c8c3d380cf1b6a23344158053040a2c3425588c7044e128c11c836d15dd08e624684c10816431c21c8b1916420e341d091a51075) (ReplayFast.packedGroup 6 0x205c11145838b0628c21dcc1190296043c33c836700620ee44798acd01f61cf4565862b25d223347f387cd2dee2b4a479c3672aae0ee239ec43f09c10ee6018946f16722ad407d88f30b822d0c2ef8cef0e821cf48d6869b0f02173c48089572466163c07d96f128de5c0c2ce94171ac60ee4979854d0a960b2c59b48f38c6e19fc1b6889d166e4334b9494168cf3004c33c968511da286caab8a3091db18ac2c146798062004c33c8367159a29245dc85c7083a0db45d1843f1eb9208e6be8ada864b231c467883b10460e2c9928324917b006459848a7942a29ca3f9c669029203e46f646d7818600922c0c01915b511e6693935884fb110c054827f1b0a1f1c4ce4119829611e408785810dae09f41b8866f2e862e4a02ec4a30cde5a3c68f867b00ba046444e90cd114d09f60a586d7021e11e42c083710c56052c13e87f2914f443c48a47f38ce61eec251866f2d1e347c33d81ab0222226c86484d1170e267c5608925171e17047cb476386e2052a36bc10f029622f4087814b08f216041b88b410dae18ac244816b0f46457c32688cd0b8221f45f385d90c7e02ac26e93b28daf2d04aab8ad48b0316043b1816d150600641b88b268b031fcc2c0837106ce31722c0c66f11da1b5c7148199291a160407880e50db6184c6a880910cf60874453840b1096598a476c6730f7619bc36b8e29033252342c080f101ca1b6c309863f1aa2024433d821d1c26227422190cd2cb21c4416f8fac8fe71fcc45ec37117d51fce1b886730d4e2a0c01880f70f760db45d590f5282e11a4184872d0d3d1d8e54186d782da00c2353c371155111e623c817883a303ec73a414b821e07b45e2866f02965d0c5b6414b83da043c5e286d70ec61a9c0e8848d1fb631b425080f71af60574088814a8ec707b40878bc50cde38d463746a783da1a9c61b46d783da29f436b8c371e9a1d8c5b6879bad86586a3b1c1ed218215e463946d783da1a9e0878a79178918b6bc280ab02fa27ac11145bd8b762f322bec38f09260664a4685db06310fdeab585c1281507b60e888b503d90ca631f978483db043c0e881ed0cde38d4315810f03a207b4337867b113a43341fb819906522a0c8ee8f4d150215e464041ed979211f442a816b11a619b44258bcf2e2a07b223cc013226107b67b48bc683a30744580810f178a19bc0f68d3d18e907b60e88b011f5607b40878bc50cde178c4208c371e9a51bc35341d1821e07b40e8857d08f218ac55d810f159e09f6337827c88f3122ca378d4f161107462be801908f251bc33786372dfe19ec44e85bd296205ac22897872d1e07445bb45bdaaae2dba23cd46f08f115f62be8019217a2694584457d8b7a15f40098f4d0c5a19b43b18a210dae2aea3b1c7630b7a15f4009862d1e9a06bc3cd84a5218e23bc44e889f0ff252c451b90b716991e6e4b381af03c229fc2e38efc8ec716f42be8f4d0cda004c3168a4b16761b5e2e396fa8afb15f433786d70c6e23bc44e94b114ae28da2dec5bd00263d348ee862d0cda05f473f45bd8afa19bc2de86d79442038457845bd8c6e15f433786732dfe19ec2de889b219219e44d5899708a21b7a33cc22d1a2e50bc749912c8b7b210461c457d959e292c4818bb48adf1fccbbe41ed821e07b47334479aaae2cea1fbd2e916e107b61fb80310f3607b4585847916110fde33987bb0ade0fdc567866f1c690fde1fb847d085e585c0b59679178e466c33689ae8adf2c145e488ef113a43342b780fb2aae2dc43cf866911d915be194911706420fde24e8eb286532f24337965b02d50c4619483270b39043eafe810f0ade0c442be8c6f19ea31d4b0d889f0f9a187c1fb8aa51812435c636877d1cf90fde2b7810f062215f46378cf518ea29f461b83f716da5c44a6943f78ade043c188857d18de123c2548cf3186e33d463a822f21ae495c0a98c6d08e61df41fb839b0e4a2acc7d9457d9dea2a043b18b71117a32042de857d1e9a19b430f86d70cf115f62be8c3a8ec719cc47e876311e522f677a916716e212245408d8b18762f5c7a6457d86fe2a02188c56f021e0c442be95b918dd15f62be95b90f3515f6adc8b0502da555c5b84311821e0c44580857d1afa31ca33bc48d2bf115f6087831114fa171c58086372e02160c44e8c37219a430497491e8862325f408783111442171c45e803116122c2c316866d0cee22748668a6d0afa23e2536d4bd15e122f61888a210b8e23248af8aba862300642458673117a26ac336862111920c44bb3889b113a221443d97130b9a43b42fb817d21862dba188c673135634841888a6c9a4319cc4d586212e26295a45ec013299218dc45e9557146d22f62e388bd14af160c5ae497d821e15bc52b8b05150218dc009858318751e6e5828d7d19011a9e1e18b6c821f57f4087856f12fa1a9c0098373151a005c5528a5f21ae495c54581ab0c3e1e6a353c10f0d4d2b96ab182f6943b035c06a8c4a92fb043c4be8a1d06e6288c51c97131e9928765728a1d14452b960098179143a43042bc8b14943b43047d5497d821e25f450e8a232aae28e250ec10f143a0d9c5794a1d92fa043c481955716bd25f6087856f06e6288c54688c91f551ad60708b5e8d4f0dcc1b38a6e856f1aac92d82ca821f12dc4c8810e82a7471c25b8dc3069e42fc6de410f856e12dc882897d0ade))) (q (ReplayFast.packedGroup 6 0x25f48a2810f131b57443ff889d0c5646bc4c6497d933a57f467a897d228a5aec51e497dabfa267467a91452d7625f24ced145021e57f44c7c92902f125f651a8363146d259e30f87448cb7171c32d48b18822278a3a2c4110e8922be2089434905f0e3441748a78c2a4ce2417c411105d20b61c6882e8deb0dc445846f183ce5b9c8a7810c8c5b04cc0ae46219a9e2efa2fcd1c32ad517c66a78a76861b0e7431083b90cda043c0f680e90dea0c342fc86f10be2126c1b196750afa59b22fcca1516710c361ce86210772187c316830d073a18840f684a30dea0ee433680e90cf65a3c44e81b9219a20b42f185f8905b06642c4857d10aa38922fcc82d06c617e2416c85516c518b61ce86210772178c70c839d0c4207b41dc830d0cda5b946a588a6861b0e7431083b90c3e18b41ce80e90c4207b425183b90cda178c339867b2d1e22740d5887b0d2a0c32316c39d0c420ee431685e31c3118b61ce80e9088218840f684a30dea0ee433685e30ce6347cb72968f022220b40d5819921be284431686430a8e478237ac39d0c421e6c1dc46f1916a03a2186c4411a690496221838f05464ddc937963b004a04941864629826618a233fc44309260e3c9bb835b24de4ebc012462d844a087430996b08c431884074457d886e15f2314c74725bd1886a4591b08be328545dd4581a5d22d022b4cff32d1a2efa1e1d29d0dea49da1dec38f24de25741adc2331d350cf61de833c86730df41bc8a628617000477e85f11efd03a61ce81b72286469c074839d0de206da0cfc0e9073a06dc00c80cd1e9a18840098673033e0d443228d5e819b12d49a2849101f60334b7888f6833f0e740db8673033e27ea066c491060a03ec066867f067233b41ad8024833f03a41ce8629036d03a631688af00620064074866d2c362274866819f07860df48658afa833f22bc00c862d01d2586c44e90cd033e226c8648d9d278e2c748cb8af4833f2b648cb8acc81d30064018858116622bf4337819e819b0c2c092856901d203321adc12b06b51bd637a860e924b4674a2348af873a06dc8a1862b073a06dc33988af2eda1eea457c39d036e1d1c33989250bbe22bc32287511f392496325871112473e743a78f98923b19a439a86b2803f247400f4907ab8222720dad6bd036a40f4610975e87934dec1e449058a3e41c23e5c7cb0f3d0106020969291af406c7134285813e0a121e4c04d07911c1e76781f71c250b4e1698f8c8e0b1c143838268915f19cc3228c8290471ddca4146a7891626da33fc3050922540a316c39d228a06da124c5e5048106de0a583b90c5a0924353810f036e19fc2518433071e122c315968f035622844e196668cff208c49241b78cda22bc44d889d219219fc49184a3120e4c8c1288dab0626235c50c81b71209248ea588ab4915f19b42f1867b115e501a483c89b113a43248669323139919fe219838f091619b4315961b11362274864887b0cfe128c12881ab21da22840be96668cff286c33f8906915f171c78846a78d4e0924316848b0772052c0878923124a128c31588af2d1e06e46a78b1c924b269456c4923849218b41dc814b021e51bc41184a3115d1e1e3c38d9c915f18acb0d968f113a52c44574823a8de19b4ba18ab48d4f043c1dc82490296208cb0d889b21921a9c50d89078af22b62411c2490772052c08788230ce6178c0f086450c563bfc8dd8e7b115d208e33f86a70f0f432444d961a8d4f36749a58a248cff19b450d85c70c3e038433f8acd113a477443d869484930ee4316814b021e23fc12445f38f0e1e0c71e4249803218842459767113a227c43d90cd0f9a55ac3538433296209242f98e6929262cda2f9c38f0956122c2f1822d23ba040c2f99357120e349c3af8e3c84930e3c59c90ed045a19a40be82491f7d1a9ebb3889b110a006435386210cda1734b8985f7167d1a9e33686212ece226c442889d219a55ac8608e971771092612492c70d522312316c3b90296043c316882306e2178c3398ad512461b6449286a71581249656a86d9144e128c2f186731412586cb47889f03721f3458d82a909622b9c43387012ae9208e1b8882311fe5c4c5a04823a1820062316c3b90296043c31646a794120172316c6a711fe193a1e1c67315ee55ac4688881141219ea1dcc14b021e04641dc83c3116a208c337848b0c5a35f42dd8723196a353c563462d904622f47a680fb0946259ca678d1e8787052c08c83b9078622d46be836715f90f0e087814b02320ee441183c30c5a0d9c633462d82f205144928441094619bc1b389b916d20174309862d0c6a318a1e1c10f029604641dc83c310452496a378178878719bc45e892512fa0f0c57e497d8fa6259e3398cde8fa719bc3e9867a924b19bc0bc946f16d22b1cab58aed11a1208e4928bf5116a208a492c98f28de0d9c5e080fb168e1cf41b68bb0920305940b1809101e90ee608c88b5077120b650a8a3487730ee448081190296128c315803128de19bc3398d1f0cf65a3c088889d03564a1cbc690cd126e192c4928967105a1e8a4b3c66f2dfe0f0c5b08e2f1711249607d969f2359240608c814b0026128c337862b2dca5a3c33d81ab113a24dc866956b120124563d494be9203287cb7f8a708773046445a83b891f302744fe48f39ad653c2194c63f065202ac73a81650cf3) (q (ReplayFast.packedGroup 6 0x39c58141c98be602f40dc96f503922dbc1b68b510956451a0e4c65b0c2a06e405e86af2242259c39188cd119e1f343e7836d0956451c5ac81c916aa02ac31f92488d5f1854208838d0cb615c41ce85f3017a06e4b7a848d23d2120c4b38723118e23344678b770b2e1f343e78cf5039209c42558b3b16e6451c11484a101562d346b5883b1e860c04557465b8c2a02f40dc96f50cb62e2c07d91211cea23345c487cd0c6a28b45a880a92879196e32d8615017a06e4246838d093e12ac8a384832242259c46388cd105651d4138836d16ae1abc07d82292b7a0cca357cb3719ea2d6232dc6150be602f40dc96f516de2dd4890841101f6233473a87cd2d724f4c5b946158be602f40dc814b0956451c882836d169d17ce05e81b92dea2a1a2ddc5d1250906e60dc80bd0aeb03dc24a824103222a4c6bd815f81ce057a0dcc65b2bfa2d0433789b70cb657f45a080bd16fa06e45c885bb28a615d41dc41b996fa02f407d80cd02960ee425186151a3e5a3c08881ab037255ec5c38437096217cc9a8465b8d5e366432d95fd06e22cea357c65b0ec519ee73a8999059d196ea2980bc877b10dc1de45f78c4e17da15bc2b9056d194e2438dc08c4310a45f045f1895a4b9a2e1c48b0dcd081623682048b8300c445e42f9891e0be227cc61309f1160e34d89568afb18acab3453d950615f21fbc12d293d0fd60a58c76833f07a40cf41b7873a06da1dcc39d077107b61ce81ec81cf039c497401983d200621bdc4830ca500169598004865311b41fa412f825e043a12ace851e71072631a8254823719bc1bd40bd8c560fdc4fe8329091e046c0e4853d0b0619bc2e380bc8b0708b42f88669048a4ad40be92528a7b072408d83f7061a27f4194848f14de1b640a594a1070a2ff21fbc32907ee072431589fd28de123c25588e12242353c4668d4918050fde19489fd28de123c0e4830d1a9e312a194c11b0cde26dc0e4811b065219bc1868b5f14de171ca724329823607241fb95e913fa046c33781c90c56120c89080bd119a16ec2e0882b10fa1f345b38b65145a02ac5a584450a7a0ca473a8b6116d21fc4b6e90ec87ef19bc186837bae862d7a11ec23d23e9046e08d81c9061a2edc4fe837b091e160c52485c70c560fdc310458393fa072408d837b091e51bc310437b823607241868bb7131a2ce20e4ca79023627f40e48583061a0dec2e187390b8e196c31f862b2105196e0bc862b0cda196a2e1c48f06f2291ca5083671495160e53c837b0392046c18685c30c9a57a431585828c9b362c59e45c3946229343158379031a291c45389af015e005c26e93b481c319bc070437b86fe0dea1fbc0bd0cd219344ce824486f7072408d830d06f6294c4f18a8e86f70c340e4862b13fa0dec08d8943091e29341fb864d1a9e525c52a817d1da50dee315811b061a0dec24386df0f290dee33d85c306f6072408d830d0d5e19bc05e86b48d5f170c1bd85828cf7072408d830d0fa6280424289a10cde19ec35749a1949a0fdc0c689a0940328c44a1c66f07ed1f4e51f8a53151e121433dc18d0cf51e565008bd48d5f38bc5474679838207341cd45a18cf2089211ec4630d5d0726315830d13fa072439c84ab023608f4a37848f11c21a642d09121119a233c3e687cf06f21d6c337872504aa2fbc84f863f18551d6e6a78bae8b430c3408d92fd143219bc2d0423d93fa072408d823d088a1d6c89088d11102441c89088cf0f9e23343e6872504aa0ca4500475b839227f411e8445061a1d6c33786e1065228223adc9fd088a072408d830d2ad61c9446688cf0f9a1f3c12a832917a9095637f85c10f2a250c3ad423d82360c343e9912111a22204883811b061a07244fe87d304aa448446887d1119a20ac2558a57140202ac31f9489047a063406789af292213745d7855d1aba167252bd121119a1f3443e86ff181e109c59b83f70c9a43a23e9c7d314330de45d34a1582ca205c0b34907887635342308fda8cf719bc483867a8a7b10441c6853c8d5f04cc9f8425586f22cda0e4c2550cde2fbc0e442558d5e07244fe811b095623845f7866d04a91abe0e4811b061a1abc50a8bef0cda52245a346af8d5e28563378bee8d5f2f643368bee84ab0de45d841c993fa0724a3782550d5e0de461887cb89562382357c9fd061a1abc4fe946f139a12ac47084db06f2307a357c66f28de55ac1fb88c7119a3284442887d015643b4aa7817d19265c7c21d8ae084ab27f40e4946f02360c3435741c9823627f418681c913c626345a38b450cda229c4b3837907ee05f459f8b37168610ec0548e750fe208720e4c7cb0cde072433d92f9113907263378b811706121c3d18a09118e233405590c9110a21f4aa790ed16f605f421d8abf043a052c0d581c9037e128c12a81111b7d1f2e5ec87250cda1f2a504ce2f16fd2806af48b4293fb0c3474e49eb8e7240124f1c66f08fe05aa4e6c4111bd5270e336866f17d51abe3578bf4937319bc4dbc48302d526be89091cf0bc11fce39984630b120644b1180f92896368440a87f2935719bc8884839abf605e206ec0dd14e1070e86d8839038510262588408934b443444e499f85f6111a4bed145146d1d163918c5a838710443be8a00823725f47c390d711fa451408781c302f219b430a80bd0e8a16ec08d499d82fa525a0e1c1c312fb) (ReplayFast.packedGroup 6 0x233486487cd1fb2136c0098c230c3228b20dbc013154e29644e691210c322a7c46684a50f9a28b44708a6a833f004c100416b8026159c553415581f6449a0a5c4392b2104661168572821f59ec52840e9a07e1832070d0cb15350176248843706b60ef41c78ea124de1f92018c2ed0061004e009805d236102f61be8a6e80634af43a3879480330dfc623401381c21d8c070814b021e01743398013023206dc5e98b110c6e23fcb7f8c9d09a23242009c0e10296043c02e8013033e2f4c4038a8c80270064336974300250066070805d07723d3405e8b108027004c070814b021e017400c8b410db228f200cc0e1021e430430f401381c2052c087805d05f200c47a6805d01c2043c00c961b113a433444d90c90026270c31580e91e8215e45f440e9892a3d34070814b00ba128c36c8d9d1a3e09445468a97022206ac0cc84b1086e3bcc38b935080632d0451e8c8b1721006600c8b2515aa289c6458b04802700c400980bc81c33074070816b02aa4304074416b82aa05ac156892901c203a407d848300ba19cc8908d990d6a108c44188cd092e115c41583a104e20cdc3dd872d0e561a7c56d820d163d0ab602e95e9158105ae08c81558d2a038615680e902d6038443f896c81c34484463892902d60ab40748483017a017457b8b27157e03a402e867301c2055456a40e18452134407042ad817a0174339839d125205e426882ac82d705acafe816b017a0e7402e898f29c60ab62248ae9124d0386582861d1635017602e845d01c107b625583970e860ab2070c0e100ba4534070805d0026046e24692bd0e8e0a9c48687c3065223da070c5bd01c2123c18681ed00ba187c31a92bd12062edc33788ef0c6e226c44f96ff21921fe4622896b0f122ff40bc81af216d038618681ed0c6a038408d8bb681c3038432646358c3e0c34526884114dd187e05e830d15e6288c0708ad083db07b42ded14500b907b62de805d0c6e10a40f645c7887251dca2c45bd8d2a16f405e861e8b7b16f402e892902f257ec6cf45bd8b7a171c30fc031131d171e34a80bc8b7b017415385bd0b8e2ad450d8d8b1599171e2de866f00ba24a40bc92bd0e8e1ddc2ef861f2bf6102c31a85c70cfa2274866955108ea1e8a31ac4111449187e30f80e115f218d4870461fad9243822dec05d054e02f21cbc305091a449cb788a02854f0c1424684ab24124af43a3813f121a265415389590d7a45fc3968eac85f30c3405e8af306ca288a02ec05d03d200640db82f928de0e5c087814b2aae2cf425186371082347c5af81112e710e5e60e805c85f30be402e8c1d021d0be617c814b00ba07a40db8373149a1f3c4208e3285f31a5402e82f9003219a41169121119a21f495a85cb12a50be602e82f90b8e236c89042f9abaa28d44208a3080bb0174adc805d021e1a5417c405d85f216f402e885d0026187c1cb814a8c3f0be402e885d002605e42de81b70d4a2174009861f02f101762de88bd0b7a06dc17c805d028a3d34352c6d912522b4202ec5bd036e1a9455e8ad1123e18ac02e46a5a242234444089ab0fa5187e4948a228b7b0be408c801302f219b430f90c10eb6052c2de86a48eb712ac47087870db24304246836d0eb51e1e8608119002605e424691051252353c548461f85f2187c0a581190d2b004c4c7461f86e6046417c879b1462128c08c801302f224a451c8441091a12acb0d87870c3e227451d968f10f60e3c0d584030d2a599a3cdc11905f2004c3cd81788e2f0e3c1e0956d04fe0b9c66a871713010be640880bd061a19cc45382f90c8a1ce43158f9e914f204405e88a715762bc46c595b91441229e40888a7021d204605e816b10ba23b44088af101c22882476c85d017a2b344768a1a9023217405e830d13721b64511416b82d6204245ec14b2bd22aea408c0bd061a1f4c568416b817a0c34337881102d5229e05e83672bd22ae242ed46f01d11f4e4c68ab48f9f23fc526479586522172373c6eb08091abeb5295148c3b0c0c9f645c186e60dfc1c28bfa8b0301ac0ef4243a45e4f0c12143f78aca0fdc18b4171830e05c222ecabf01d3046400c803108ba19bc2c085c101d2260c58b458180320464074858112522c522c0c11901d2117433780192e4211d46a7881088bb0464afe801901d22b44018892915b50e5e4948b0a83db4ea4870412f872e117208cc119158a04ba0dcc01b0d5d04be08c80ab037207b40a5812f0946378c088866f04a620243ff922902cd04be0f6814b017a04bc2c084ab220a451c30e458183da052c05e812f0ec62f4c1dc961b113a43342c046e1838e087a08cc0bd28a604643379743037107b64c681b88233046405e81ed091a12ac8a384c10dc22f2c1b68bac8dc302f48e39257025206f410786df859e059a0f6c0bd023206e40f6812f17aa1e6c1dc41ed82321b9c5f386df1795046605e9453023206e437080bd0956451c88281ed025e052c30ec36d174d07b605e848d09561304205863503721bfc9ed411983721e541ce811903da187444e90cd0dc2160605e839d025e06e411a83710b011e560dc95fd0dc218d4881889d219a1e548848bd28f2b26943b146e7872602f236fc49b0d6b24e4af746af888625747aa41c9886e0aaa0dcc1b9017a12340e48d7b01ee09044f6865b82ba06442f94615a7ce44fc2348e948be7)))) (q (q (ReplayFast.packedGroup 6 0x2e7a3a2c01317091d0e0098a448e6f004c5ad472b802630ca38bc01314d51c1e0098c2e8db3004c51746bd8026323235ac01316f11a960098c8e8d3f004c642469580262812343c013199919fe0098aac8cfb004c652467380263222337c01318c919b66bb84ee8c9b113c5098637941e3af231ac009002a1cda315c7071ed5187e7d687591f2d187670981eb1d9d1836061815b2c0117e633390df023103a63c480e88be31e14a02425f8c76482a12dd2ed1f0e191c7c385650cce36cc478825b04be1dd403c915b0489179e46e94cb08be224409e45bd8b521eda2d9c6c1257d15e6363953683af075c388457380de143a284c145017e006422189d1033205e41c8948d152603ac4bc8d51012e087227cc5a726dd13c63338d86892f004c0c18b951992117600988f5193d115e37285f0872f1a1409991e1254a378c0b280912609060e1be8397030657f421184572212234c42591c51782108c469884b238a0dc45e788cd1056246c5f1838313aa2ec222bcb6906e2514c5bb43ff8bce262400043bd81561c421cbc18311ea0e5a1dcc92d11990e5e0c195fd1b3233e459c88cd0c320f5c3e68b3f145a0dc459b89d51675060e0c18c4d072e57f45ec4397893a59e41b88383082e31d460b89d51929060e0098183170a13c40098c4f093a21941b88c9707ea27540a8967883071ce430c8f931f3e1d643a887570c823ea47db81831f610d8e0099121189d0c3e3d4830f0fcd046608c89ea86bf1c945dc42838506341c81787912159099e7cf82671f510b060098f4f185d099e3c68000838b16cc27c8267038a14ac82942678a6e5b1a0cbc739207105460098267193e109c614414d829a05440ac8dee826b004c54a8423154d041e8a082c122ad02fe05e89ed003205e424a8107060a129ca5084db211243dc0758d51017e02f40838495294200640bc863d0c7e06da083c0bd27ca0d7c1b18135036e1ce400c81790f1202f4255950f13da125411689330816065c083801b0b75065e00981cb032e026410f8f4302fa308ca1a8c1886c700640bc863f06be06de39c81b686bf1f2c05e430d9f26056470742ad8396085c037925d0489093e0099497152904d605e801902f212ac39c88e109b606dc31f8d71026a48ca0dbc0132e7e1c447d441978a1202642ac415380262a54a1a8a9e826b125432b85d1032e4222090c01322422a5205ec0bd0233199c00c940f02f102f64fd820100260c34553401982a6451400c94af017a054c1dc867f12e502f600c94af0926054c182813502320ee200cc12127ca06dc0188019070e02f200cc019151900c601893e5024100c6090824f0062199c1eb820d02fa091424a837d070e29c2018c121049e00c424181530f4623343e688b1228a2f72018c153139a2a5c018837f18a1093e12783870559093e0a99143055a048486b8667049e08340be8245092a0dfc5dd424f855a04840a9803106fe093a164c67104521ff2127c4830cce083430c87a302fa233412287cd08c2118c5168bff0ce2054c25682a3087a0ffc20081ab0eee1ea4a32835f111a0444407824e855b04840db82c9055a1a1c91886130eee5d32156c121036e0b241be8153055a0d8c1c18a5a86c710f4a3b42c982a612b486b8a5114e623a41bc8671118e298c44282a3087a0ab4230840107fe1ddc0d59464855b199c15641b78242054c018c5e3045a12541648a9311ee00540184121802606dc0a98363091e528460c86190e02048464b841b0efa39f44df88b917b6433409a956b189d0486009848f2942306438086190242313cab588cd0f9a560a1b1c013036e374454a41b7836e054c24794a1072e32f41b1866904a23c321b1c01306c61ce434c8c691ff609cc1bf8a6a872f054c0db85e3026a046a1b1c0130906301c30c8d370f4506de4fd815282d71eec0b5415382a64f940db815306c652bc637838714f90d8e0a993e506c50d4e30c835310a90d8e1b98153295e06dc546847d072e0d8c537439782a6199c24a8365848a05f41adc7a30c320d4e8e790ec82a7004c0db815307ea07fc5444153836e0d6c25b8153220a0d4c22e415386b612dc8e392570bc608b41b2849322ce5234472921502a6219c4c38d27275644ba1b2c01306b606dc54a835306ca313a0ffc01303fd0d6e0db8397077a06dc1ad84db08ad11760098c4f06fe2a521adc22d06b6124c0cc838f1f7e10dc96386a9118a523222bc01318be0d9455343bd836e0e5c00984b1077a0d6c26d8c9e877b12540cc838f086e35021adc01306b50e5e1cb83b9802607fc52c84cb153d0e5e0098c9709962f6a1adc36f152906de0db835b0fb60d4c898435b80260d6c0db90d718fa0d4c3be84110c3217e4621435b802606dc1ce822d21ae495c25b81bd06b60804464848f072e0d4c0a98c690d3211ccb1c877d1f650e5e009836506a6315a1adc01321ae2a7c3be8411065352cc8904201802637420dbc1b70652199c25c82008653004c0db832917a20dbc52c43299b3206da186c01309721eec2b3837115110be63928744855b0914128c17d041906de0db93e5036e199c100c20d02fa091424a9130836f004c0db8c8517a2273426d8c7c836f004c0db85670f7612ac10091210c3223343e68a2d11c22eca100c0130ace045c100420d8b9a1864a4b42018f7612ac4709121118e) (q (ReplayFast.packedGroup 6 0x46440ba847282ab27cc9ee9608819b0c1424682a701f60ccc138946f120612240aa87211a8e233441580cd03da23bca3a88f082d701740e1800711ba108c44d816d03862374211889b00ba001c4d5840b10f604d41be899c826b03ec270405d8386017413e88dc80bb05ac102813503fe10b44f1829326ee0174158c37d108104d6100813485270dc44c74205937e08144df841703fe265213ec6d9084607fc44d4223871e00640cc849302f23a84b3381cd1a52101410e863f2e4908160ff8972838707a44dc842f085222344d584b103fe070c3dd87b50f76466c48f862703d219146ec90a7040a0aa424988071f7e1c9438d959521410816aab878483a3073c4b041c3885e25ca0dcc7fd035e1e6a0afc78d06fa1f2a09dc94328ea19f202fc49108e6478c02f80f3139d032e0ff93410e8500d61b886b4800b032c0028575092e04ec01a81b902be36145d287c7289d057e0dc84910aea0e4c09d8005019600d40af80e702ca059c099812d01e60b3c4ae936d043a0f040df916d262a070c10282c30596386c28988d51c5614ac42941c3917a19cc1b48706837312442ba813b006a057c0738de3133219ec73a895d103a00340dc83910b4219ac10e83c502ee4804927855712ba12442a5959d03861c2c9b68d270789070e0799690836f1eec06341a9883624e209dc0ab0152024407380cb1af6001424b8639092200d404e936d078a55b447c86431a4e0884287870f037e17ac49688bd07ae250a002c03501ce06a409d81b711f238a400241b781961eecb0580350352088c06587bb043a039c4ae81d11146351413e41a981ce354404e80f302cd065e3dd89bf032d032e91b8035856200d406580a9088a125c54980f7092a196c12040cb8562514c06592d1126a5bd40cf942d0b45032e15881a9019602ac0db41a9860a04ccb938355095a111a065c2b1072600d406589352dea070c14980350562032c49a96f50386067c0af81a90b46566439782c19d3e3d1c3a8875921510a4e160939b052516963e994310f29070e06582b1072600d4b7a819f1fae12f43db81a913be070c38343998e461af2160c9d505823cf40e1c7e50f361f4c0e1879483530e4c0af8de30cf604442d5800d0aae4bc490082bf0351032e1588393006a0e6436186c7019603dc24b96f502ca04447a181a98fca1e6c0d4879487331c4415880350e16468c4288505240a342c24b85a3033d0b6e09989348563110422182afa8a624d2102c7e50e6e1e6c3ca88650f19072e2489510806b00d40e5820f03821b7a0e8c63f018f1c444ea8fac806b07440af80e702ce059407980f7026604b4012881d1c5216ec2e882af0b4a528c063835908c20e649b8866b1b72184401a820505b60ac430289d51cbe0b1480c4611888a1eec3688fbc8b4b174410c866b1d510d662e894a3018e118419a42af83a2059c07980e702ca04b401285bb0266057c751832f055e10f48ab910105f50abe0e881650266059c38c8331065e03cc073812d004a16ec87385d11c52207407b815f055e1c44557866b057e18146dc41d181ce02ac05488f91c5206da002c0a901ce23e4388809d1aa2001410b94a3006a275439c846108ce40bc26089be800b039c04e8d5111f21744054860b000a4a74b7a84d0800b057c05480e7013a354447c85d10c1608846bd866b0122207433180050b4a0d640e846058e561c1cb85872309be412cba0904e83a302a491b8934832719cc1b68706800b174400282170cd61814305415f81ce0744a1e8091013a02a447c81930d361aa41cc815f1aa2528c3f3800482bf039ca1e88f90326174c0af8091073225443f99237092d064e0e88193287a02740e880fb0d2e184494b9160939f1184a8e4611a87a0274054815f0d2e0a4c04880fb0fe6159407386570c22125c246833308da11a42608951841e273a308c50b0c221bb42d641939e1203ec504859c82bf03ec0b380e701f6058c096813302be254424896f10aca02ac04e88f914264db4a22859b0cae5a049899439065a12ac49a415f81ce066c0c988f902bd284e07d859d1cea28269b89702940b153c93c4a0387ea1a7c4c18d811311004e00992669403004c63d4935802624d24fec013194d27ae0098b0e800f004c00348978026225a4f1c0132f212756009973e93a3004c5fc45678026159a4e6c0132c69270e0098c68937f004cafa49b980264aa24dbc0131bad26ae00990dc934b004c94f49a180262b724cec01315fd26560098a9e931f004c544498d8026310a4c4c01317a1260e0098b0c8b93004c2e4497380262a9a4b5c0131561259e0098c7c92b3004c5c649578026325a4a9c0131975250e0098cb69273004c658492f802631aa496c013199d24a60098ba0924f004c668491f8026332248dc01317e5240e0098b4891ff004c5fb48f180262f92477c01317b523b60098bec91cb004c52c48dd80262ca246dc013198d22f60098cc2914f004c627489f802632a244ec0131529226e0098b189123004c655488d8026327a440c013166921fe0098b2090f7004c564485d80262cba420c01314f520460098c56901f004c5e148078026317a3fec01315dd1f960098c348fa7004c60c47cf802630423e5c013180d1e6e0098bb28f2b004c611478d802630a23c3c01316d51e160098b948ec7004c5cd475b8026) (ReplayFast.packedGroup 6 0x1f4a269c4b709a505c60b8818916f923aeb128b8e89a7134c8c848a3aa2a4c02269c1371b7a180c90343d3a40a1a22149c65d0ad61f9c6dc4137a9c60a4c09b88fd228a0dcc16ac27d13050ac61fa836f111903661b786bc81af035c06c8298852757f41588973228a0a4a158c0c90e8623f436c8137113a0614a718995071a103ca0c413783fe0ac4adc813710820d9c8a2898e856304dc45181ff2bfa0ac209bc1ff026e0f4cafe8869096e23f436c89950e86122420e90c72a0e1c5a09bc3d3238e04dcafe8869096e23f445181ff0db226543a182d509a60a244ed48d9870e2a62464c86b113922de446878510d624e2456c9b712e6263c1b48716914757f44b994e3127223f446e81ff0fde2232069c49101a60cda199c4911ac60a24069c0d30665221e22a88fd092d21ce21a8d24883f226c20f87fc90cb1e543e98a012bd64422429c3fd1fba1eda3edc3790f9d1f0e31991c089c7189c27147879e5e39840f58ee88ed73c6471681f320511cee397851d1ca91cbe37a871b0a66146c720471b8a6e14d4482470f85ce100237acda520ca14e429190668ddb3e7470681f31e091b7e32b86848da310bc60d43ad89220eb235dc6b1252d1a8e2a5871087bb12c41ee464d8346193226bd67f1d9a276426b46619e061984705467b9a1e0cf2330c1eb1d8d196e217863faaae2d4a31cd36f0d4518a61bb81ad17e918466d6861103d607e477f46119c0e07bc6fa46058cb21a122f5d49d281d16ee25589328b4b47e404545a1a95e05b400345758eee3fb22acc7b92335138624593f6898b124c9dd84f1238e205c92b44ad893a51a2238c15f07060de440344198832201c1b8898c88a7260c1b3899c88330d9c1be869e87830db41b387ca8767245c43943ab9a76400a1a7c47b2eb90ca699a8453116d0a663c383b3167208bc25b83c12c621ee48c78fed17e21bb41a7832916be526c011848b290a2ae45b08fe32b4611cc4c384c5169618cc5ae83ab0c060a6480a43298f0e0ecc59c83c11fda1ddc2418419065233d499a8ab886532da420c878707823fb43bb832888330ecc59c842908222ae486b8b6087832d8c20c83b32bfa2ce21d9c78707820ecc51a87b9070e2d8a1d9c3b315721e1c2388b650c821a14256862916b912b61e087870f720dc45b1447187821e1c3dc8b6307662ae437f862f10aa23343e6879d0846105c2168b5f16c22d2c09286f488cb056c2d04419870e28d21e0c7872e322d9c34c8dc687675d5c5b183b316ca1bfc3c3918f0e761ee4b8c8b670d321c8c3b590ab115a1c44866948522422d7a1d9c3b30c665d5c5b187870f723e8a1d9d75716c61e1c7f687770f7218ec5b48671035e43ac44390cd0f461144a5a84cb0eee48c45b043a98e6e03243cd43918cca310468c437bad4a3e521aac6972b150cd6332946a851b08541d942058e4a2d9a095c7230e4a2efa066c231051a0814066823108ca08bc46c812b023a0234a2c804501ea559419e8006840b03341188465045a08bc253833511b204ac08e808d0982011407a8007067a0d54ab2843307da081450743559fa2014a19ecd2319b207ac69c433584620a3614687c313ee5bc2146c1c3045a5a9447580530e421984bcb42059b960cf4004817e819b0a341028445019a1c444ea8d60851b11949fb4205894e119426041c3811a05fc238846500a61c840e140cd88ca129c2608133088a11040298721046208cc40a847108ca08b40888205004a01cc03a833d019a0cd491388eb19ce296a066c44508761104205823104662054117828d0ab21f0c31f8641019a16940bc433d9b96578c4d68ce5058e3372102c0530e4211c42328009011a05fc0e1cddb066a19820a9c1530db2123c05f8841113a120c4ca838d01922394250822906f223a438b88c7294220ec181898e82a722743f78994819312a44c881c306f6232434c87db13860d5467a8007095209745f894e3132a0e4420e87ef01922274b8f843f247e0f12064c22d02fa054c10285e52066032419e439186aa1f6c0e1837b1082121c46494e3132a33d400387170832541a1bdc37b091e12a40e191911cf2090412e8bf112960814757437b891e12a40e191911cf209040be835529c61f6c863894b08162cac0a943558952070c8c8825d19ea123c0a283551cf209041bd953303aa486a1bdc1c306aa12a48c88e7902ad0d561b981c319ea23240038bf129c61f6c09b86bb03aa0d540a086bd131a09f43948699078a0e1421f87ce86ab070c3ed88c917e204dc67a800709520974a7185e5228a09f64b387ef07e9081611685e501920ea20eac03f007a5c7a0e1d5b902f200640ea96311bba070c1c8848f1192259413e8240838712a424784c10952464424784a903aa0d54adc81790032430400391450fb62fc4038820512f226544c781c3093e0c04193861b06f6227421f890b2a661c5c3228e1487230754adc8179003212a47bc919086ab09741aa41d589524644adc81790032073c0ea91832b7205e400c81cf03aa03b400387db07225c7c4bc923f07810f167b18e0b03ee3b1a1e0c64503ca10cc0f643938e4625aa1c8c1d52b7205e400c81cf01da001c3ed81370bca07b21aacd83048109f62548bf100064642102c10301d612a407e82d5028a05e400c800703fe07b63228b331369070e254848f045a))) (q (q (ReplayFast.packedGroup 6 0x1c34c97971b6d0e2e00d8493123a5b4c124434b896a0b5414983ed00ee45140ee93450462006c8a99155247209f48c28fe3069646248f1953d0c0e0ed42ad838b02ce0434905857d1f3d0e2e25a847321ca124c156920b0d32001c0858db702ae5e5a16ac29307da0b542558eab20220e2c11793e9238e046c7f1834b0ace36f425f963c87170fb42558eab00ee45540ee823107163f8c1a589f90f690e2e0b2871f02350b5614983ed08910a9e54b8a3d15562a3214ec1650e3e032a149c27d07da01dc1499157241e450494696f28527083c8c2827d2c1a0fb403b82970be24af43a392770eee181c22284430dea481c45e867d12de250a13ed18507da01dc13e91350dee4dcc970914119f6157495e917b1fae1e2c3b2829d228a2e7414981e7038605e400c80cb0e3e055c93d91fc853b450c95e84b500ee0fb410581e122a20b54b438e6a8527482c8a281e709e909f68c282930ab609f403b83ed041606ac14e82a7071607840f3844324161ce4277839bae8a3e7a1c5c2972bfa4bb40bc901107162364656438b88161df41f08833219a0e2c9748b8e871720d44238458854f0fb414b81ab081624b44a1877d07c220dc40682a7249624b41f689430356102c14b877d07c220dc40682a72bfa19fc2b3829d096a0b541c388bc85ab08bc03b8445097e2fc4695915c854f367448d429d87da51fc1fe80772b024622149c3ed041e0ba4a8481e12bfa56da13ed18507da144437a82e9115506061ce8113030209f450186a509a20a4a13ec181073a09f416a429382261a7c441896684fb538c0c0898307ce1a920c0c1130d3e215446687cd030223f486b86a51162259a0c0c27d073a044c34f842310aa234c4258293118e20c40c080a913120a7435290db12ce10f439c820d0c3205f4816821d0c86176c4a6429d82261a7c009898904522154466882b118e06042118483053a263422d883b07160e344368966853b001413e42938d3e1ad40c191c511fa262213ec1130402263a0c0c113115a06044c681130d3e0e744438d991311060608989fd0d3d04561bf898c8227044c1ce827d022a044e0898982822b120c21495d50d6a133ca8387ce822703ac14987db131900de0d6838d094210a446388cd219220c4415824d0d5a0f6cb0f83a3022a044c3bd829d006e06043e24293888a12ac49986b501d6263488788cd1056431c1fa829312ce25441c68a42852712ac86383f5088a130423089330d6a03ac4c6910f119a21f46a68d7f0d49054e0a98293091a51641cd82a7070a1cda1cdc3850fa50a9eaea83850ff90a4e14c8185914e57544ce415381d60a64af488a68237054c06540eb823603ac00283850195046e18d800501d61234255818507520c1490482a702364af406695fb0f0223dc1cd86792c2a33b433582930ed10ea6075800501960e84af480eb06360014065837307e90e861b986b4830b0614255831b000a092c67a8aa521ae471c92b83a902f21f4c3ca885303561df4208800110ca1ea424f890d0f9d0c6e0758005055b07fc0654203871e12942b740eb800a27b40c2848d017e00640cc948d21be11040bc80eb0cb238a46a88025142208741568069122906162b382030c2a0612101c567000a032a0c2c0cb258202fa065c18511ca032c4b9805d1b25032e3a18203132a032c4c7831b113a23d4afd80168637080c9e3899481971d0c06595e91139032e1018995071e10cc245833f019605f4b33895f06ce21cc42042038e8623243a192fb0e860614472848904060cfc1e68d1b019e239c36c8441063623cc38b431b8e7a08f61b388408407080c38b823d06f2210211ec98f079a29a2101c743030a23944c782030e861b64bb695d51139080e244898f0942089c101823d113a0e342089109118e2334468883b10561f441d08d1b04e2033c18d8ed1108108f6a45898e840712342458841113a04841c68411295506168a28743131e06144b9849b00ba25dc4b94185a28a263c3a18185047a1b6492b81ab040610cc21f89950e2e1c04271894a8407061424594f8830b1d0c11e86d9113a12040c2842922122334a1a87f910561f3492b8995074a06ac0ec8271002e189c516879d04061c5c37c807d08720bfa11ed2570356435c4ca8cf5002e08f477a889c847b12243be84112212231c4669483106220ac3e6862307c2587c11e87970cfe0a5c13887170df202bc17d414b931e1be4380814b0e2d26b6862898e935701d44ae93fc80bf207402f49878f763daa4b5d25700e2471a4b2c965111a11ec3a2496588ee12043c2495192ce10441fa494b826e005a482c8ef01921d1246bc4a1045220ec18095f28e9b12d41e8874c8abf12e43dd41558abe055245bc4af1b4646440e78d72907b07fc45b47f5886e088a213c427000d1cee17a87108e5f1d443a58f8e8e3702444a846f58dea1cbc38d873b1c7d1dce04f939a8c532e9c0c68b3686ef18a41bb8cb888cb20f400f44278346079211ec701084e1e5a028c6411cea02ac2328164803f08f405d823d257a5054253913f0f12235c9e383ef0fea24143b9925b003e1c442a8894b1666014211ed2bd0f5208f41f7869c847b4af43d4823c91af10e4a2c94770175099e39c82668ee7235c9df877292c3068c39c81891d95252e1bc899c92171c943918c02920b1f2c3fe87371b9a) (ReplayFast.packedGroup 6 0x32fc09a80c7117a007c0308021a416184c24487a30b9a2334468887d0fa2176411d84dd004104ee4008006818f04ec11c80c7003e0a4c030413b89c204ea121c41d10e108e640288d3003e4ba4030415584fe5c1a09dc01f00c2031caab885c818f031ca4d813b2c15031e09d93e7018d04ee09d87b9003e08e4afe837f019504ee0aa82d5003e018424487b9123608e42508725221e1e9c46388cd105612ac09d84412916431c33988f30e0d04ee16a801f00c2089c33e813b071a1dba11cc0eb0cdd05563dc801f00c203ac3378d8b0cfe11941b38672803f05549f28155003e51bc44b824310ba08e43f782d4847308e400f815528de225c12188e310b908e61218155087208e2121c1550486136c16a424382aa007c3348f0d02fa51bc45788968473007c0aa946f0cfe1c1c42e8081017207fc44b86692182090c6fd82730cdd055609a8155003e3d6445e4193917623a20aac135003e0e7c62c837f154103f62b28747257a4b3c2d8813f19ad00de2189506803f03f409a88bd006e19cc00f839d112e123c0aa80f701ce0924096815d0126064a0aac3670cdd00de07e8135117a007c1ce88971ffe5db433783790e0d007e07e867d026a22f434387230f42231c466882b090600dc33f8155003e04ec13888930271055609a88bd091e19cc25584c10816064c09a88bd0192246c26788e105aa21741c681ad069100de07e803706e619ca01bc0fd0d0e1c8c3d08135117a032448d83850e0e120c2478695067e055416a8037294221720aad5c306fe19ba09cc699047103f69f2813501fa31fc1b9813501fa31fc550942306ce316207ec135055603f455094230d321d1c7c787511f5d03f61168135197e0d2c09c84950cce200c12280cf01fa0e2c09f82ed0d6605cc64c81550cc50e2e3fd834b826a0dfc62c42aba8fa1ee409a8723197d05263aa8fac826b0e44afe82ab0292018409a90cb141a1c8c469838b0f4e24ac42580cf02fa0dc45e583832cc61ebc606840b242231c209ac1350556321a0a4c3912bfa0524a11837d071504d61b883b500c20e44afe82ab02922f2c24e834b2f4a5994422840b0f5e0e0c638813518190ed60a48f590723448c155c37d05550e2e5de814906960ed2155c387228a05241c882ab14a6508c5de42ab82920e4411a84b9093a0ed4a11838b145211f41ed950b129e51042058a8f05560b521edd12910890ed60a483b5108a43341ed439180c245141c88a7514a60c141c18a651b322a3c29d90f4872345141c8945317790e460308149228a514c1a5433b886a0cea1bdc39125aa0dec9434149829219fc0ff84b909c6046425f896d112d138e271849b093a19cc8a2891a89c701840a49469112d05260a4800506fa19ba0a4c85d08fa57f448d84e30292157c8cd414990ba0b5424c8415029225c4030414990ba0b5420a847d2b962114866960f0e420524865868689c749f449644bf8cfa062442e425ba5da199c11684bf0aca179c12d44bf8aca3d4c12d4481abfa2a82215ca3901ae2e02212ca1d1fa91086308800687c31f4c4a0873687530ea4215842511190ea63c684210fa50e8e1d1887b031a226a1d1c189030e1d12030c3a907462e3c3b1806103d21ee447d406187462e3c3b1806116fe526c561406187522e6403083e715850186241806116860ea45cc90d705aa1e8c9ef88b080c30ea45cc83a3171e1d8c24082d51b3a2024866806107c2526c9058b7f2c122e5a030c3a3171e1d8c12583a91732120416a87b900c112061d18b8f0ec61ee4b0583a3171e1d8c22dc7b900450ff62f48f8487531d8c1fe863d1586184c1d48b4307462e3c7f685590eee0b5425081ad06531074194879887fb1d8c1d19011171d0ea63b183a3171e22fcb1843a387460e1c51f43a39ce20b543b183fd21ae116c1d183a888b71d8c73882d507fa10363c4863d039a17aa1fece7105aa2b0c21783fd29c6364c5a143fd95862e64ba795fd16850f8631e84cb17310f6e865837d21c62d94630816d224231221dac3712cc60e0c1be8c3d18022d9487183b520fe0b521dac40d2efe1684624434b86960df442287ff219a346c8658d47019e589c630434b86fa0dc461e82352cc6105c16a95fb0696438c1d4c4b903060df41b88383187a049460043a385aa0d2c25c838b0746060c21b81c907520dc45b943a985aa0cec1b8838318190e8e16a838722460e0cae18a648717508c05e434b86960e2c1c38a5287170df45de837107062f2c4aa8bac86970d2c1c583a31262210c86496e11732508c1be8c6287472b0ca11837d15f10e2e0bc838b08fa21246c0840b070e438c89182ab151d0d2e1a581790716258cb70438b870e28a21a5c37d0696001c57c80fb2de20dc458383511b322c4a1a5c49d06fa581c1a58809108a5b84b31838318c6328c205833b18590d2e24e847d219a432c21788492cca332a16ac38b06960b54656434b869632cc4a193e527a22e245068c5287172364656894307164f945c4438b89122a641c595c719650e2e46c8cad069720044a142d586fa0dc4629945318f10a7eaab8b8e853b1d648554293846a213c675427da28a455a0eec27d07da01dc14981dd0be25dcc14e41dd80ee492c14f817703b90a7616a83ed00ee12d414991452472454c0ee801b268a0d2c0b2838b053a041434281570cca)) (q (ReplayFast.packedGroup 6 0xc421b843b07020d8e08c87d30e6e06dc0eac8f502f106de2818d74818b00c421d8437036e04640ea94e3018a1f4c3c68737095a1e6a0eac031087606dc0bc84370232007c0ea845d0f090756293838107c106de018843b086e0854062878d09a21f940c185271af616242e687cb0e5601844ba40c5806210ec2688537006210dc10d84df0e72426c99589c120ea415428990828063086c01880c5003e02ac0db80eb0882496c39c84df0a6e426c8e68fef057640520dbc0c5003e02ac0db410986c21a7a062c0c501d608d2068c0eb06c503160ff8446806300c4205878d13661e52018c3c300621cdc00f80eb1b161f2a018c4410fa603ac107821b042a08b4247971f03aa00c478681790cd25274b6981092c72031406843c38882086c055809d07861cdca3784ef0e561ce4030853720a90f0e11384410fa6024407587cb08fe28043ca820f043655ac463883124ae1e6c25090db10761f941808303078612aca2d811281131444044452f8a22172227fc51109fd13f628884fc89f7144427d400b8a5e002a298c531001514b6296800a8a6f18bc00545358b8a002a295c52b001514a6294800a8a6714d400545278c46002a292c5250015148e291800a8a431484005451f8a3e002a28ec51d0015146e28d800a8a33146400545178a2e002a28ac5150015144e289800a89f314e400544e38a6e002a270c5330015137e381800a89af1bfc00542038866080a266c63d0bd512fe258870e8903125431a412f85ce04ba0aac43f02a90eae9c083aa85b30b6435c41cb8d8e072a215c1e90b69060e25c818280630e7401844258dd615e220fc1450bf1106e0a2811887ff1aa42c143db8906165a1dac52700150ea68608006874b06041fa401d8912007488743218c62002a0a7ce091f1a053c74c42e389560b8c863879a85c703ac4d0870108620b8c481863323821c8c86088fe85c703ac4d084310e02243a124c3ff2ec9020e041800a83fb40dc22440858c9e0c82019c033010a1b4c8e481fd02ca007a0fec6d3009e4dc4901853f0d09040e90186ba806700cc44a938b26e225349c59371010a4dec081853f0d0a007a019c04f00660532081c6650b26040a0a6c5ab0581040e4a6801e810b1b4c8e48157010a05149c5804f1a0a1bdc03d86d3029a030c01281fd0b26040c8b8924f0ba616ac4bf4103809e4e2c042814d03fa164c03d80c302061acc67b41fd828a001c90a850923f9053636991c90e3d02169b8853f27160b8c36991c9074a021412481fd0299092604293710a7e4e2c17186d323921dac0ac83a883fb205c0f24085874a4dc429f86d323920ed4124871f010a205c0fe81f71db10ed636991c90e3e0564042c085074b1b4c8e48156810b4dc429f938b05c61b4c8e481e5010a0e921d4d38b05c61b4c8e48dfe874b205c6fa43938dd20e4627c850e87171094215409f813e024c012434d859e4a02199c7570ea240c2124c24903fa1a3a0fccd6f066607bc0fc8df686971bdc3758120867f08740038ae915c50cce76c8eb703e637ca0e2c1c50aba002a194c5b7001509b60c7826c864b154439d418f8eb2063a179c2f30e210c6e14982d59f1e1d647d242938eaa0a4a155c7571f5d0a7e27c864685271d5c7c6426d84da3e32139d24f02c909668d98d3f0e11093e0488858849339240fa8df6847b1b2c8e54239800a007a11ac37f070a1f2a111d2fb03fe08d40f483a319d505c60f48170840f281427a80f902cd076e24e820683a75924ab08258836b06d4218842d08362c6a0dac6d12d11066687d90fe82970ea420f88dc826b156c37a800a8243155c26b800a823706d400540cb83fe007a030c4df0015007e030801f0196018400f86d9024221a4599811b00ba25cca38877721a1048608d805d12e6364c47240cb8fea032a08dc01f00c210cc0658223023605e4065801f00c210cc1c78493045a3efc8cd8789285e24dc1a6895f03b6074c4c793af23f208f208dc0cb0192239436c8627003e018421984a5071e124c116811b10f2231c876817d288e599c693917711420484ab5884082430d4473492c8823706bc33890c9110a595487593a9131d01860308973132a126402e967880c3265400f80cb00c21b6420e811b087e1c5c38086332a0e47042438721072636ec420411b8b76032a030c9950196032447284a10452007c249831b088206648b3884100c252341c984872ad60c0c0678324818f18cc1944061935a007e44e801f019625cc08c89a30db1007e065801f0236227409088cd105621f43e6806109b61b62030c483079a10a40c493350b7213343109507074a1d7437d86fd04e200ec3bf814b116645a4312401f913a032c00c85cd0c321b640c4824e8017031c09a801f00c2092416a886b1932002c14f8b228017031c09a800b154208e466088bd003e018431e8e29241632fc3918a0d26821e9c62c817d019e0ccc2f981628493031c09a82391982007c030829f2bd22c8c7b48c98801704d4063801f117a08e466081450d2223ac65f85650cca01846c58c5909120a7caf487a316463264468863d29ba1f444e3823b019e458c59689f50086464c0058009257a1edc0a187e919a646842c34239826a031c11c801f00c21c8c6da8a0d11d61e9c4638c591542120406790c928a62f9c63f84a3299e36aa11cc0c7026a) (ReplayFast.packedGroup 6 0x257415681bf0fe223e40b342ad886e0e3c10e83190152117c6aa405d80ba007a126d2bd2bf61ddca5b892882a700dc1be8784806f00dc4ac83490532054c35a914512060c543a2948b10f606b420e83a109424324418824d02224af4156835c862b00dc4ac838d02a61ad48a28903094e0d241b5829908220c5443d88d70abd0c5601b895906920dac0a986b5228a240c208838d073a12844e6829906f223a439b88c7088a0c5441d4153806e25641b0874506920a64181836b02a627349f6855f918e23a20a9c1532b72007a1b0c4ab06c10e86463956a86c3122c2608349053210fc1b087368693054c00f95b902a6007c1a494530d690d2601b80eb10f6157c4818959083a0e843a2838d09060d24a1043a1874210fc91b43a186da1cda156c77722d5054e0ff87450742054c15680eb006e25641c6887b081e0c1448184a72be65082156d1450741054e1bf8298806f00dc35a8465003e159c15685c70b2e054a01bc5870b6a1cdc2d08483006d16d6252843906ce442c14c45a190f603ac14c85a108ca0d9c35a45a1822a007a2cbc3790e6d161e9e387448b07033c0be857984fe034a2bbd5fd0abe061cafe93410abd15bea3780f71395157e4ac81ad12051576111874487470e8c0d187391d95156e7bf8f6f0a2e3e321b2c00704a203541b28201090f57f400f4365800e09442b284b7045e199495d8381238e43cc2ad813c84a304dc3328565045e3e8492b413ba50e001a06ac0d5091a04ec440800704a251bcadc887b1342122426588f506b621fc44d817d08ca0cec2198a17071e55b489d895e84a304ec06a88810196226c00388f510f609448ee40d58276267406a83671305035606a8abf000d035609d8881133a03544ce848f000e19a4243836481ab04ec00f888110f6035451582ad11350e4e03a83928ab7191c33284e70baa458ca35869b225514ee332816502ce01c407a8565046250ca14ec757053902163278085160914e68b08b2d2396059a06cc0d911b5144635488c51fc906ce0d98a2706fe2bda284c1772a5113fe0d1863689bf1e540d6879a893f01845c8447f870e11fa20dce030a2a3802158cf670f223e7a11ac0012f161e443c78f98822b0174075811506fe08d42538445220a24cc0a980eb088a24cc88288a701d62044435829880bb0514065805d08360ac424f84df031a1e1226fc49f028a032c20d805d05620dbc0c686b4893f01740a280cb093e0dbc1d2449f828a032c20d93410f0901760a280cb083601741c3883d111a23d441c405d828a01740c080cb08361e146c9890287eb00640bc43e19f1a14c47b743df9c8a144c728430d9fae44620acc1591f2506f61f087b2830306048a2822724ae06f486b924b238e04f4051963b0e720c321a0c37316e1089e0a28387018906060c09145044e282c2e04227a7a206068a284df01d6051445681ff056214244b2805d03020dbc3c28e1d044e03ac2f190d724ae492c49c81ab071a127c3be83df000220cc7eb92130681044e08983f489bf451408ac373022912b61c2837f070e2ffa23fc3851755118698c84fe885b02bc0184381a416001a1b4c0890f7e1f5a06cc0d91ce2254a06cc3fd070210b43ad80d928d2227a06cc3fd085a1d6c06c83690d79036606c8455a8a6007a1b4c36906761caa216c0d9003e10b44f482a90d7a0da4395442d81b2007c21688ff1b32227a216c4551cca538c003889f07ce249a1c0c49d093623fc8a286bc81b30364ae183810e550ff61fe838714ed0ff621683fd000d10b62168371187d10b68a28bbf093a59e420b8423085a3154625812518050ff621795fd1b262efa1bacf651c1a07c478242c9830e0d6a132cdff1ebe07cc77b425384462412114c7391c1d062e281877881833efc21a921c80af19c424e822908fa4ba41ad82c90b9a186446388d1031635b486482650fa2366c1298d1b0182015c2bb87e082130dd408443c382d63daa0d4c9a503521e3213cc2790a4e22021b5c489090e0a620d4c9a50351099e98c84fc823319c40d790c9110a350c2fa811119d1039631e81828063086c018901101ca0f0c10d821509ae3b147cc84d70bae3ea477d8f7281cb00c4107821b06c602ac1e180e5041e086c0bc81190002495c13384370efa2ea41c18bdc8233083c92b80ab014a0394018820f04360854302868b0dbe1ea408c85b105da0daa1f0cebb0f690f0e018820f04361c4405585490dbe182c0bc824925223e7c1fe8f0681cb00c4072821b2416497c388810f0062039410d920b24be051e0a385290a5a3e2a0a3cf7109c23dba087cf991ee60ed47c640e581560f0c0bc80e50062086c1f0810f14660e0c51e410fa416043c0a3845d8706299a0a3c49d0816051a087d20b04962a8c6da88c7119a432443e810f086e35fc54643e1870e086c01880e501560f0c0bc83e1241658942658caf2bd210dc64d43e1870e482c5c885bf0c323e2a1e1c031041e086c1b1cef90d0907568a48684836f06dc0ea904f0a2a420a0eac51b0a2641520dbd07520860ed48364119ad023f4c22340e5806217e410a8667048a118497a821b01ca1b7c38d40c5818a298c1b68a80818b0e141b98c0a8063086c0188437087603140558363003e04641c0888c823300c421b843b018a02ac08c83c30f0a075410d81b687870314055801f0436))))) (q (q (q (ReplayFast.packedGroup 6 0x12b419c862287fb269c1fe4499920e134222ec711087a168420ac40f0dce1c22207c5a12231076621485ba80af015c52a81d91522103c55185971482007ca4d80070912116c4738a9a881f103c0ec8a91082a29041be8a7706761172207ca9b082e103a20ac1d91522007ca578007085e103a0ecc1d91546108c207c0571b2629520ecc01f03b24f9452041d9803e076454d84830f46233443e8d7f0ab2005a0ecc01f071a10449f295cf1481015e2078a9b29c6005c02b8a91082a001c00f81d91546032452084290c4e187a207c05715221054003840f071a076455180c92802290202bc415000e007c0ec8aa301922904244845b00ae2a6a20ac1d90bb22a8a0ecc01f082a2a6c86b800703b22a4426286311481076620a8a9b21ae001c92b81d907ce05e220ac4b7082a001ca6e83d702f1105624c85f9082a25c22fcca41093212e41e6801f0bf20664b3c4631abaa2a44117837d14ee0d441b88a848bb3007c3188a77096e53741fa8a4121ae2a6c0bc848d29361764548840b105918c600f84b729ba0fd452090d7153605e41be8aa3293620bc548462f8092059a311c01f0032005c2ba8a730c46287c2fc829908fa1e8caf488d314de212c7b4898514e1188e2ba8a730032005c23e842f0f46234c42596171346542c5388a6f10d229222bac019002e15d4524801f0c4615645384625839a4862311c01f27ca0a641b588e7143e526c4358a6e8aeb007c06494e319ea0dac5388a1f00af10742ba93348033015c539801914de007c9f2949b0532287c1b582c88c4316847dc4057803e12e43108a492e9e287c2fc8057053118863108a6f0c4611f400f84c505320b2450f4623a1ae0f5c53846218032007c31085f907ce287a00cc623143e006431046238852189c00f93e51fda208c14c462191ea0a6230fc8231fd918562508da881bb037451d4611835a0c84b28426780ce099a05fd4af017d17d6057979c8a7b0e546aa416d8a7a0172078c16701e2059410f89c500ea05b22f9c61919bd17c603095688bd71e6c3fe88e70f2914be78f85eb234605142f582b9015a37e43ab8f270b66447c2b880fb062614bc736887510ee00a43f187df237202220b0c7e90b66447c07d92db09ce4aec0b085d30be517ae36087571e4d179e2d091b287930f2427a45d98f7253f20eac1d52c82218222dc45b003d1716245843f218e09fcb6b806327f10f861f085c48b270e0c06243178b260c5a02cc2c500b24e444e945c9805a0b4404445178b92145c83c8513210d145e294851720d1172682c90410a3a412a2e0d2631e9516862d086c31f250ff600883fc8acf487468b45238b823dba20dc5671c9d002e20d800b0a463db2280c0670a0117162e2904a8acf159c82645c78e963e422e2d0690a3239322e0ce050a323dfa2ddc321156d16e605485b79c02147c7b645b58a56382a2d0c7570d821b0c7d843fd87fa316a2cbd3e5003d16263ab83e187c2144c28f8e3687c341042958e4281830e3ca29849109625bc40b381631f7e4d5c03480c105160a2413f83dd05ce47e44af87e91f9e174c4de40c1866e1244b788fbf060e059c0b1806928a612c41f089cb1d06034c36586c912ba00fc06080b70006496479b85892c8209b22c4c5890d02187a2c4c6890b0f1ea413643e18cca14e4905420799ee52e4927812083b716ac090416d8aaa04d43628206827357f49f286671a1604e439980f90b1205b4905847502ce05f4309821700fa0f8454e837d1782076c57e43e198ba327459383792176309c4a684d682730f843338d0b140e04e21f0c55f295e4bb44cc864686bb0d741f08e010a5238221f0c4e307c1159e28c852b20d50f867b9852b07c1157e3338194892f309c5a98a2b1825046e08d930d092d156e5a98c13184e2ffc4458c248a431484289851f1c751486723852b20890e861d0906d1ca2146482744a780c217346b64497892e129c29085251cad129e72184f920e5125e72d90990a4641e222fc50f0de61ec21efcf392dde00ec71843a18742410c28f8e38874314ac1ef436f9bba3de408643618a4a3812102c2990e4e08121aec3e11c090d260c3818916790c660c38298862b4274271908486070c0c82b90850a563962181c30320a214cc71d4303876a002c72942ad86423e8a14bcf970a56384a126cf7d1f2e144c7c442239efa3eb42948f96828f4e0492f8166821f051c08741418cae05020a9c55b02a63dcc2898f8282a714a428e8f6c828347fc304405d82820174002812593f6106202ec05d028104260a0805d021205042688496821305040849453024a201c1bc878c8213050408480050559042601a81410d3e236c21b84b1000a219c40383030212194c3c68271049e02a4a63965305ee030c90689ee828327ec0a080350446054c12689a11b32226a126c223006a05040a9801309a2581c477974f1121054e47684d102a5088eb168035003e088c1b2415391ba1a7c44689d7123d050601a8419067624d201bc07d02cd00d60a98299028200dc3c294530069050601b801f0f0a0c540a08903052e256400f81ff0e8a00dc3c287af108e1f341264141806e471c00f878502820c561b786b4852f0c5435a84b5006e1e1400f81ff0e8a054c14c92bd0e8e1ddc4b7829722350c5601b878506de007a156c24f055a006c0938900855b) (q (ReplayFast.packedGroup 6 0x12240038115139a007c1c693ed28ea00741808271133a123449d40d9802a032c0038abf003d034608a8015134200d400988dd02d61eec24e814921f101562558015000e032c00f90c7157e1ff41b68982802b036445a8035022a273406c80cb003e03ac00a84650212203c40888a709120344250838d00aa231a084c0d9002a04240a583790fa5052e065814b003d042606c80150196007c232810906f21e540a5d4a108c6104a084c01501b2004c065801f071a104439283db04e20424054844505fd04261c68411006a1c941ed910f118e1214065801f01d604544e689eb09420156263883a802b0364065801f0026044c00a80550152111417f82710956130423a836701d6204445380d1071a104488e4055822603ac1e0401581b2103408981090069004e009816d0296015417580150956067a0a5c14b02db004c02a82eb002a0f0a0a5d2a100ab032c00f80130dd6054402a93e1065649da02ac0130dd60154065801f08ca0acc4cc815080ab005402a816d0296261a0b6c05500261bac38587c708e1015649a805500261bac2128fc91b1e11c202ac44f002b004c065801f002a015423282a3000a11c20a8c5a10e11015600a805509b600d49bc840d022604260758367125e229c1dc80d0802b004c8e686eb0212168438480cb003e0364255910505d6238400a926d22ad005600a800900ee17d2084c0cb003e004c8e695d302c903664fd805583fe1062009c05500261b1c0a884ab2a4d004e08480d900260174009810901b203ac9e383a2802704240a880eb091a015400981150196007c255910b0e760c942258549014202541a6816d0ba23574305860922a64a449fe416d822a03544e881e116663bfa0a8c10900aa032c157801e81b3032c00f849501ee43044e540558b42032c00f8013015a1c2437286a1081e02a417a8109022a0154324827902da054406c84be82db04544e881e11e3648dc0b5410980260454065801f02da04240c285a1015a1c2420786a10dca0d5402a89d103c2192413c8f270e963ca202ac0552369067e49983a2830b0454084801302da06140f085090e2206ac2a885490c121ddc0d48379101e26740cf8810835304543cd87fd0f2a067e25080c6830b11c400987110aa2032c00f854f0a925634084816d19fa0454255818504ee549c3058fd713a21edc2f9852e830b04544e18007030a404c7f58f270576137a0c2c633000d0546065801f0b420bd405684148213004c065801f02121eec0a885a1015a46cc207891282a3032c00f81090f7611942e183c1074904260a881090026032c00f85a105ea02b4384840f08ad0426084847082db032c00f815f81520ef20a8c4190213008c0cf40d9872a1602009c6f90196007c17480d900260424247815105e215bc065801f28de1114003840b0c66032c00f946f138647020a8c0cb003e51bc20586f90e560ea4391815108821f0c0034151abba3ec2084c01305d203640a8810901d600d408a80cb003e12240af879b0ffa57543e993c70f2a05b446388d121921f4430a857f1a3505b6065801f0f4a365c390816d05fa1caa0afc01305d203640a8810901d610fc1d14109806a04241e08367087e11140c241098f9e10fc1d2401382a2106406c87bb02a2102c08a80cb003e057c39081a9006a351c46390c900261a7c476810912723d5c00283430c2a2372009c115002643e20d4c6c10196007c24a80f703524d74120415f8f76032c00f943d02be3ed41b8839882bf371c46d41518196007c3a3869c81b30364360815f02a20d5414a415182be032c00f815105ee03641978cf1129a075a14acab30e99057e065801f02a20bdc06c815f065e059a0afc4190196007c0a882f701b248dc1aa92a103ae16444a6415181b2032c00f815f19c605740a880cb05b6007a0afc0d90d820ba40a8815f01961c8400f81a9006a1e9c067862d126906a6065801f09aa0c244844151a46e563406cc2e901b20bdc0b68151095606a4260848b2bba40ca0d4c0cb003e48dc3e584ab0982122c3e9841106ce1e5423287ce82db032c00f87230e4a1cacb8187ca82a3032c00f80d905ee1eec0a88f6b02d605b40d441518f760544aee903881b3032c00f80d9287a032c00f80d9052a0bf495087bb1f6a1d5c7cb43c38f760f0a005c00b1c0e3e0428c8f70852b036436380cb003e4efc14a800d0b09036636380cb003e036424184ab0982122c9df87730529120e09280d9862648dc3dd8dc701b10ea67518fc885fb059c07d918085d30ae41748dfd057637ec36391a31c1a1d4470242e985720b441628f310d8e468c7a887511e95094e03692948473385c1628fc484535cbc17d4201a37a33fc68a41ff819608e20f6d327026f010c3174115890e032e08a80cb026e0e741d140cb83da032c1d441ed81960dfc4ce413783fe032c08a889a819707fc06581e903d9032e0a280cb045204dc10082e911e1080611482010fde094a114c22905d357ec10081ff06e6044a114c1ff03d20804255848302b224cc225822906fe0dcc17481130e8e0bf2241c1e903fe25842ae42fd85fa243440888a709060e3446b942085fb10a420e895682b34f940ff873902b1012e17b82fd009652e2296c69913863ec21fbc66507ed131636591f0895b08cc11880248933422c827852d2105103620684988673) (ReplayFast.packedGroup 6 0x736159819d098a091c018842d05ea043a0e3c247056606741fb8d3b2c1a0fdc159916f026e1b2c44a819d1a764dec12382250816087c0e681c7069a06ec37c85410c121a643bb885101a611140ab89cb054e11d43cb88b911824334425950b1e810fde12382b3033a07141edc6c11d464ecc38443d3809a45ba1e1ce750186059212dd1bd1215065e12d83c30a36065a1e1d0210a2a40921e0cf711f02144c7c5425ba04e40a42899022800b096c00243bd8fba001219ac335000903060608004827304e400243b58abe00120c5c18b00090396072800486c70d8c00243a7927a00121d2c53b00090086010800484bf097c002437b86f600121d1cbdf00090e664008004872f481c00241bb837600121c6d2bb00090146028800487030f4c0024379899a0012081c10300090db64d48004869b1b7c00243438c0a0012197d41100090cb62788004865740440024311872e0012184c41f000909be137800486031db40024087810e001217bc9f500090bae358800485d33fb400242e7ae320012171d3d100090b6e9f78004859b52bc00242b3a81e0012157d48100090aa69de800485474fdc002429da846001214ad2a500090a2e97a80048513232c0024279a5da001213bd255000909c68c7800484d3458c00242478c7a0012120c63b00090806320800483ff1ee400241d78d1600120eac685000906e6341800483531a04002419f8cce00120cec6650009065e1da901e82d705ac7bf85151edd05ae28d83b51ed9057e0af8005241602ac0a3810e8237088410f80a90061042614e8e8921190216084826d000a001c2b28665023651ac68c808502b6482c1fb85af0a9a237a042c005000e046c68c8165026605ac04241258a66426208dc005000e199408d8b2d22c2059c002804323921dd4096920b020615340a5411b800a001c2ca8125032e046c03783f70295065e00381090b2a065a092c007021216540c28125032f49a40904185a41600120b6cd1323b617220b5c007029203520b0c5d30fd105760a5806f02350526002856507ee05220a5c005241604548b1811b02b64c149434149800a199435891390b3e04dca22413b8a9a04962a3811b800a19948b0815b0ee9045600286651e921dd40ad85388213042408981671e26001400391630213001400386650d0a0424002800702ca199409683f701ea08c4323854b0a8a51ac96786c102c1044e1c08004821300140038109241615442f3410982b604ea042c00701f6021207bc137024103ae68c800481cf00149f784331b9d03660028045102e05bc7e686b10cce4672068c59d00220a02065c1d5000902fe3918be881271a24002405d800a508c05f801f1a5a001424a83050cce12d4123881912f100d6a3e8004803f001424a942a803b14d41948056802b4f94002c0050039004e77387591db9001600984b1006a005400281e90196007c07b805d08ca133c499971f02261fdc240940908da024c3c4942f252a102456b8624812700140f48115064619145998f2b06da06e43f2405d802600d400281e90f76134439c86451666429a009c035000a07a40098449032d004e00a84ab221600140f48035074600d400281e90896005400980cb003e03dca37971f2812059c056864b028e15f484d8759093100d601a80e7000a07a41e1403580ba036406880150922004c065801f006a03dc075827f086a505c0698e830e4206742f2809309d24504677800503d2004c325811a81d7039c0688934806b039c3dd80e7006a017406880150026052449a87a70b0624aa073c05d01a2005400980cb003e12ac95080e7278e48dca3f80eb019e03dc01a82011d721caa075c0e7000a07a408a80cb003e4f1c91c805d01b2005407580d30006454c035815c81d70054b78811509564a8407393c7246e00140f481e12472245c248828b1f9e0e9c1ff935704d21f9c3a085a281cf032c00f8015000a03ac07b8035019e4f1c2bb80e70eaa1e9a075d2a10956045400a82e301a212449e3923701d60904a0483b72a1e001400991bd0f2a06b478340eb8196007c9e380050aee039c3ac8efc80bb0054065801f01f603ac87a8469218e0054065801f01f603ac87a962900ba005400281e9002604543dd89ff13a2078479787591e49017600a80cb003e0aa402e40eb81a224d400a9237002a20a4065801f28de00d407580150212049425580d1262a03ecb7880d900261ea40b1812d00be11b48de828b05120c441968fcf104e1fa2092c00503d2045424485ea8213004c13640eb8196007c00a80fb2de203442488013004610cc1c784a526ae257c3d482e70e5a0b02073c0131e01036600a80cb01ce007a068c0150196115200ac0150196007c0098747157e015634c82c0802b106400a837906ce1f3c9508112802b005440380130196007c00e946f13861a6416a401d806a555c002401589720492002c005000e005400e80cb059a007a00ec005133a00741be88dc800b0054065801f0fe60074009800503fe270c34c87bb21661d3c85540058196007c002801d0e8e106200ec0150196007ca378007116a032c00a801f28de001c07587390a5900560688055022a00544d080d9003a128c089401d81a2005402a80d90226007443f81092bfe0db43fe4109802a114a00ec0cb002a00d4068805511364424466882b118e))) (q (ReplayFast.packedGroup 6 0x41ea11fc20106f202a41238239260e0e0208fc14d035205940f6823f0dd248ec08f824707220cd4003822d03460cf211fc14d03da08fc28985b6847f07b42db81098a56380a072c14d02120394075c75701d503960a68109047e0b040b285ab02424dc4072824505f60bfc32380f9887a5292072c14d26e208fc16081090652091c0b38165028e033c9c180f91fba039423782af092d0ca60a68647048b05240a3423f829a04242f381510dd207b41ff4109829a08fc1948109048a0544a709090848b359428b82c100de4c14122909282130ca411f8d65029a0f1428b810905810f1611f814d0bce0544a7083458ea242c2194c14d022b497c0a4811484b70524323423f8eae053439c823f04b509ae0379077260904260379305021209160d49076847f179c3ab874b2129053611f80e30aa21ce43aa87572115038e0a68201047e09143ab80e2848b08fc3ab814d02ca059c11f85c7048a096e3aa8f8c848b3f74af2846f07320b8c485414d847e05343ab8e04829b0804042823f04b61dcc103814d05e21d5c0fb414d84b605940a682450241081e0b281a3034a05cca8c819f053a081a12dc2b902ca08fc0a287571e72171c01685ab00b63dfa016c02d2bbe204c2e440e3889e038c7ae41f79d8207dc7ae4245ad9650f467b423f8402096c0d1819f0126096c1008d2d034609140b386db02e608fc0b2829d033e35940ff866304d6112425888190e3a04cc462426b8402096c0d1824502ce05946b28d2d0db605cc0cf86630b520494120804504d63e3c3a8837484b70494122816704b60ca219fc1f720690ca619482451aca08040b283c50cc2030c2248e6b00e200941f581771f6a06a42de866286530914120820103fe56e416d81650cc20e9406181e10f7a043212dc24504820804b7689e70cc10496100808481d70494075833f07c1049607581251c86393428e8e5a824b0494271851f20f10496843852520d103ae07581250b6a3932092c0eb0a563e3a075cd6506520d1412d80eb066a01241d5932702490eae19a8565033a4dbc15b425b9eea25a41a283290a160eacb6d918b04b6461c77281eb1e590eae8c38125824a421a1a2c3291c6e396c19fc6c509da1b1427980ea86530ca471b833f1cae1384726433f867e18041a2918b0cc2096a1a2c33f0bf635941c6433f92d2359415b432989c63e3a16ac5fb07190ade075838d00924a5c34d8697103e175212dc007048e25a212cc699000e068c3308f8f1d8e3c0c0f783291f3609162a882d4843b153492f417b80de052a0b5d07b09c6391a096c44f1e6e1132087c10f030a051a087c10f041205aa068c07d1dbe138c3c340118022104c2d08258802304b4008814702a5004600881371f8500460a886eb026605ec096837901a200440ad83fe8023059c0088cfd134e1d5c1a28c3e81a308742078245024e04cc0bd812d0b5a197412d800706f20f840ad8cfd0e7611e41e380d11dd5096e1bc814704b623e410d80a904221c447e996810a2e371415b890a84b7051c1bc83fe825b08740bd8127025a06a42d3833f249e08c408e805302fe00941ac824719f615844ee825a86b319ec003433f83520de432f8393063509160d4969d0489087609681a9043a197432f81730c7216b210ec17b024e06a41bc833f007e047410b8003249e087418d433fa316049c0968167102e0114012810d0462064492786470242103c6dc417b824e04b40d48379103a0ff4012841102f6462c0b9924f07fd087620791b682f70de4096841107fa0eac0938025103a06a410e835926f60a7c2d681210cba1c447e9817b04fe0bc4233910b067d0d661ac8646843b0de420883fd103a06a410e84ef082a266c3108121249e335c3db441588260bc4388441386f20b02208c15b066e0bcc18d43fd801a1f221d5c12d103a049c0d48379004a05dc92783fd07563f0c1ffc3e10b121d2c20d43ab875604821fec15b066e49049bd815287ef0844331925102ee0f6e7e689c90b010a6e686829b007e074215fc2bf092d0f4e525975715010de669d83791d4605440a943c1a2b24ac409043799d460de40a883c0872301d41c843c1803a135c7c6437982a20de40d4872100a60f040b2857320ee09b2194c32905010f06096839086f334eca77810e861f279c38942ef86e22972159c11b08410a9e8408eb11a12401a11cd32b023e05920b5c16b07810736123832a8063111401840cb839a032c05780a3048e061427741cd819602bc0e68247015e043a065c24704720d3415380cb0a921824bb88f84854f091c11c810f039b091c0e642398472091c0af822500623d6a11cc9c1048e057c1128f830f26091c0af8225030a45e483a4225808601bc2a180b4842b08e416882bb1c45071e10a8503038d087e19b83fc842b071c104c6e902a1071e0db8247069a0acc304819d2ee2071c4e0937b020604dc0248de502ae269c31141c78b42091c1a6860903ae38a40db830f038e20542aa400b8aaa002a081c6c5020507360e381510cba46aa0e3c151081e0bba0dbc247056606740e38225036e0f4c1ed41c7856606dc1e98247038a085410483792596091c88a40cb848e032a0dbc2b3033a071c11281b7048e071c0e692cb046906de0e381cd048e0884159819d098a089410f8553036d08967518fc9015e054210fc6070505) (q (ReplayFast.packedGroup 6 0x59401880fb13361ce448892710dd216ac3db804b0faa0fbc7a1849680970024188815f03d2041c02540978012043c1a1834d1c22075a034c00902be043c1e181651cea00c440b807100d21b8412f81b7038206ec0e38d51059e04dc39c809905f2025a04cc73900120144205810f1cea033c04c883f040a3ec204cc0090256025e84f905d0bae3baa034c009068601a404b917d253234c204bc00900a2025c21b82cd00d2043c73a815f02ca205c0ea819d07c20ea40f386f127fa24443638d94812f01a4004815f00a207740878e750062111caf285db0fe233140c18f430ab501a6004805103ba043c73a815f02ca205c0a281e908860bc40c290b50e7249c42d580970ea201a204bceef20c2175c851404b828a012c034c3df201642546bc8e5080971d5c1a24009840200242f38209259e461c034804a8013025c1008069048e087c1ae89690012356c2718cd8812f080403482471f1a027400e8d61043e00241ae409185ce1ea49674069842201a2039c073014a02bc0348091012e0d8c0bc8099248a0e5c3d48248813301cc0348363085a08840578099012e08d488a87a90f561ce41d7968b052a1a346aa4073812201a40c2801d1f1601cc27b80cb0122149c0bc407380e6103c04880690c1e09240bc407380d20614336815280d3024401880bd0402091c92b80a300e608740218f49047a4dc43ba92cf26aa03bc0348fe307a9028e10082470bce4cac2078329003a0dea039c20102a60804123809124ae025c2b9806f260a02a405192830156007403940ab840206a49439161071a03f490b4073843608041238072815301bc10082470122086c05a803d04d200740394091812e057c0558091048e052c0549305002102a6055815f01521c4408a8152812f450c04b815f013a3e5a04bc09324ae025c10981d7033a080410e8190812f025c109c24701960cbc27b8f0e812f075c0578097056e09320e6c40f0bce1ec204bc097015e23541c040318062084a0c8c04b0e224d8c0a985730dde0e9a039cf5d2656101c9238f8c80970424104835c80630ba41958201006210ec222844100e6012c0e695991fae0abc1718731051e067400e810b04a901ce1958213088a00c41cc824480970cac0e6819f07ea0b3416d82a91a160644a37821704321b6c122816500e6012a132c69b2b4d09560ab82550ae9065e1a8833880a301440874139827205e2000c001032e0d8c30d81788003099420980011eba065c05681852f160ac494c80630665104e0eb8f5d0ea21ea47b244119eba1d647b04197830a099492f8265021e07a40cb806f25461dc21ffc54905110ff62e88646852317f40ef42738c8e043a11fcb37175e28345d1407980f2080411f407980f209049a7827280f3225403c4273848208a203cc2730092191c03c86cf09ca0a4440b81648523078419683ad050f0434b73917484e701241178165018601c440b89c9076a05dc93d810d24024ff203cc9e7050d017e0b381e90c8e279c02f81212d9609f407d829080bf07a432381e113ce14fc03c8d0f1b1a0ed4191801b02ee0cd4086832700be0fac13981a90c5509f61148241029a09f40248287874a13d213ec697050e364417d843500ee09f40f042298c8e1804090822927010f8e2c8814d038a5cdc67b4013941e004a1f0c20102be5bb21d5c10b008a0f0c086421f843e0eaa1b0c0ff0eea4b3c10f8f8d06c2452a084c1090a450dee123817904220c2a07fc5e7259d03be0348565033a167c1bd80ef01fe485a15bc2e70439093e837907b0a52411210fc21f0a3e138c7c14009833a0adc1f19445049e00340048638878b122485243ab9efe0d847c643a18a5614a473043919c76138c82d43819f2e3eb429484e31efa3d2470943298aca15849674187830e2cf20e8c4af03a2464218bc049009a0a2a186c4a903c109c60fb8e04849f162c69d423f80924a5c34d91e527020594038870d071908a62c6816500e20c5a10fce090a3a380a0b5c22902d6087c28f8e608453423483785251ca5087e28e816a83db411428e905a82f705940b1806f0da904262db8513021105766128c312e9e2eba08fd0d3001d03ae61381af175503962ce821e813b0804123809d047207b40ae85b90e21027608f820101d6085c04e817b26e2217ca2283c701c905ee100824701d60c6c0bd8ea30ae6054a0bdc17b02a503ae100824702ce0594075812100ea4c1428786f30f621edc008846b01f60d541d540eb840204dca2280ea842707fc05d41158402045208fc2470402086c1098165047e051c08f845d086e048403a850f1d46039208fc201047e051c10d8165048e047c388812100ea16ac008845e823f080411f81470436091c221811f024233ec11480e4823f080411f821b048e179c18681511d46047c3d842458402051c0b28711024216ac138423f8436059c07d819d02ca080411f872121ce014c122812106aa0e42122c35502a108fe10d820101d50576100824702ba08fc29485131f060804289815d048e08fc08482011d4908fe11c824f260a0b020aec2010a5214ac123815d02ca08fc11c8075260a1d4472e423f82ba080426e83a102ba08fc0b380fb2499057611f820109ba091c0ae423f84020de4294852b09ba091c11f8e610472148211fc20106f2091c11f82451d4615ca122c5290a26) (ReplayFast.packedGroup 6 0xa60ff844c804f077403e83cd07d60fc401680272dde00a401582f126ba379c697807f25e100b60ee86c508de013c01984f4801b00340eb4027828a03e480383fb20190036083800f1efe016c03e801100960514120810f0a96003401a82e702ce046c01382b905e23ce4b77802d01121f647a5916901f20f341b783130542459413a402780fa059c0b28efd04ae3d2c01783cd03a2009c023846f01f100be02583b308990036008810f0a96041c0078f7f009600dc08d800d00b211341e6811d1e3a3c5c08a802f01f10476025844d079a113c008854b07d6403c08e82c501f3016c008814501f10476b77802f1b4e01fe68a918080b300442a5824100b6012c0a282b905e23ce4b7780890fae206c01681e1079a1702016c011028a02243ec91691e3a3c5c016816d00fe0164790857106264aac791400d80fa3bf40b283a50019046e0078107021e46147854115858a3c5a087c0110482027c083800f1efe016c03e804b028a04840878f0b211a078402f82df079a0fb4743900f005203e2087c04b006a4514173816502ce04dc27a81290246074434b810d22ae0a840fe405f80222254071824100f21b4c02f4107809602140078efd00fa05940b3881703ed003e007809f03e23d7207cd39124c5003e03e800f05a23ce49cd8107001e0b4479c807d01e207ac07c4107801e0b4479c82b9035601f4025813526ba07e417e8006801f003c01396ef005601f407cc04b1d820edc10340f1824a0042007c00f013f012c042400f83e63e2c03e816703d63dfc76080cf0022090402d814501121f648b4804b008a003c0a681a3034a1c8444a8591027205a46ac8f6f1e7217bc2f6816d04c21f042b1888e801f00441ce83bb076e3ce4007827b0d7e422c2a5904e80eb0594008895b0529004603a80e901f2041c04f82310096043c1fe838d035203c41358010820f01d4074810f035203c411981270ada09ac2d8407581e2043c0258075045a067c14f816480eb03c40b28075021e012c083819d00f60a7a083c0f102ca16ac0878107022a059c087804b035208a4068411581e20594087811b072606a408a411b81e208e40b280750292043c0b3804b103a44cc1ac411581e2043c91d80d0820b0e841c840f1820a043c07885e7240a041e0088092820b03fc07840f98e2203e2078c0f102a503e608780f901d206a401e80f10096054c0bd85fb023a493a07cc35d01e3051c087804b04b503be303928881d3075c7cb80e90aa21d647d640e981a203c407484dd1f2e144c077824e81d33e5c06880f101f203a40f640f981d23e5c3a885e720c503c6025860104e503be26e81d70aa20932068c0ef01a2082411140ef849a034606880e985ce497a06ec61d1e15034606e80e90df205ac70980090df214c427190511ba603bc00480d081df0b5432340e981d239841739187052e38ea074cf9701d203bc2958f7c81df0b9c8c340e98a560374004839101d20346003918b01a103a606e80090c8e377c16a816a81bb0c0c06e80e901de42342998e6081df13e42708e5281d30c0c06e83151cb103760dc819d230d035601880d481af0114b7481048197355c6b0851d1ab5030e3af8276816f035c06e40b58312063455a40b182fa0cb2055d50b093a4ae204bc2b9032e010a046c3eb061a113201ec0090c8d00ce15c808d007a49d40ce80330a7e0752021c2b90b2500ce028808d007a00cc2b2819d03aa0ae4021864726e2336c9b7404380de010a01ec08d033a0ae48b0809700de00f4055854703a902ae05b804b0169025e05580330572025c7a740ab8572067419a808d0dd21b049a481d4811b0ae4967805101560cd4747808c81570ae40c286a3030a1dd415c8051015600cc4ef40ab833a209411e92d4811b1dd40ce9161104a0482043c2690a7e0bda03dc231011a03d40e14033857202ac0198cd500f645cc95e4033857202ac0199275057200cc05586f7066a1b049a4818480670ae401980ab00f6067416b804322c200f406180b1010e02d2061c19d015601ec0219161007a012c0c28547016d010e11285430086012c05b4033815600cc04b40ab8eea3f7496740a985ea113a052c1a3011f283c765400d8126067c30681d70062030c151848b091a023cb73810d001a012405480a503bd02a67678093033e00c4003831905021ca412c40a586da180408440a38b66076a04ec0150062001c0a281ff013a384c0408f14813b001cadb95c905023b3a04cd5af2545025e19a8ce304d101ce107807280d31b1c072405180120612025c00902be05940878e75009604d40e291a904f2033c1e1834d006207540ce937b240201a404b80510faa03a46998183057d0146004803103aa0674034815f009607149bd810f1cea04d444a8051088e53fc07c82c0812f00c400481d5033a01a40af804b038a4dec0878e7523520f0c0b2813500ea009402881dd037e267a034c009021e39d40af8165009604d40e291a904f20f0c086920126f622544d5404b8012057c08783c302ca39d4034811b008a012c4ae8075030a2442025c009021e39d4034811b012e05f40af80f1019e00c40c1804b0e421e7c46887d1046e2df41068b9280970024034811b02be043c0788e75008a069c118834d00960e341d5404b812e00240af810f00d203c40c1805102364d7473a8045019e)))) (q (q (ReplayFast.packedGroup 6 0xcf434c83310e320fa417f403982ca04cc0b3801300222664afe804b03c2279c19181df02ee0a1c1f983f910e60f94118800f029a109a01bc01b02ca04cc0b38035004e012c0098011133257f401b81e113ce077c14384b1046205d4007831a806f006c0b2813324b207fc013804b006e12c401c8587025900e60b2813324b2012c009800705965aa43264037809600da00dc1ff00960044056803b003612c401bc44d006d006e01d8039002202b40999259024e36240ad801b03fe012c0098047089a113c09680c10f520152023c011133214f401b403b80720044056815b03fe004c2a885490a9e0ea4132839700d21fa201cc01b002202b40ff804b00ea1d1c3d687a904a604b420280370aa20ffa01bc04b036a104200dc011015a00d40ff80270096004c4cc95fd03c20c8c0ef84b1072a006c118803702c601d457587470f52094c0078401089e34549569299063500de01a804b00222664afe81df046207842588323014202b40ff80270026001c4298037035215441fb856b0b520f74921831b0d9a4a2c34c80630d560eb43264037802202b401a95fd00960784258885302b626640ef8231072a0c8c05081ff004e004c00380370a9216ac92180ef06361a6413180d30d56193201bc011015a00d4afe804b03c212c4429815b026626640ef8231072a07fc00983970f521004205844f01821a641a383b1006e153c0724037806a07fc013836b2bfa012c0f084b110a604440d58013000e46f411f80ab0c7d00d61808010801b004417d8047001a0f8a017c7571f6900b600980110096068c0a682b2804f004c0088999033e0a7413c81950d320532009c011030a004c01381650b5600ae2a2826c8053174c1c640278022266403d8185033a14e407a85650b5a0b9c07d8013004e13940ce81612569009e0ce946b0aae49343d487151d1e1cfc382401382760042007c71925b900367f8810c801734442804001801e00347bf8011004e06ac032800b0aa604d4056801303ea17a400081ef1d823e3427d80df10b63ce48b4937d1cee5d6c0ea4013801a3e2a005c00d1f16009c0d5800f001a002c0fa800103de3814760935d1e72004c7a595411f25009e0158efd001a002c7bf801103ba00bc7249007015a1b8c033802909fa218c410802721020a9c163802c804f00bc006804b0022002c72480a1015a00a41ed816f1db23dfc0ee900700ce1b8c27e885b001e153c8238039006a3ce415d8026806b1324841402f801a0a247bf802f001a00440058e05015a00a40ee8f4b005a0e242a785d71edd00b6371801104ce0f34016402983ae004402582eb028200a2017c00b005e05940b388171be500be008804b005e05bc06c90d51b1100be00681dd1daa00bc15d8f3909923b72017c0111efe00340ee8ed500ce1b8c27e886310420d340eb826704561b741e68e911db61ea4304802d809604c40f0402b9dfa3d740068f8b001a003c00581fb1c0a3b0400880a1009609e48ce401380563dfc0068067002200b41e682bb002500b600880ad00960cac226402b8c4e003a009c6e308c1003e006804b022500360058e05002203a4056800d001e012c0148f5c801f004407480ad009607fc0da400d802203c42a880a1015a003412081d1001e102c00993c7094a1194947910b029a0d54b8240139dfa3e3416e842f01d5003e0088241001a03a405680f101420744009802d0096002c007802b1eba113c77e80eb071e15447c68755031e0df42588f8f0f52098c2c7830b255a3012016c0111eba15441698f3909923e4a015c013002202b47ae828d1f25004e00880ad00964f1c232814d2bc200ac00981a3053a51bc34c402b8022154405685992e0a00cc751401385b600449e380f1015a012c01784fe801b00347ae804b0022003401a8241053603c4056802b0026056c145802d036a56e40f0402d8cb64f1c016401380960044006803504820a6c0788551012a02b40158037002610ac1da865a80274f1c25289330e72004a01bc1b517e2078201ac0f1142a09c2015c00d001600440158f391b62154426c402b801a002c007802b1f1a0b747ae402b85720044120804b0aa20b0c03b8d67136245144f3400d80220904005800f1efe012c0068551230a00d4046802b006e11ba015c04b0022090401a808d0aa2003c015803782ce01fcaf2402b802215448c28e1f00ce1b8c2a58e311e720f7c0b3802b024900d6008855102ce004417882b90aa2461470f804b010a00442a8854b07be3ce403386e31c6200ae0b288171be6009c42d84fc804f1afc8b48856801b0044025802700223dfc00681251e720904025808d005602842a683db02de26440f083cd07da1664017844f1ede3d2c7c6839d0076047c931402f88660b6c016ca0f0e723b72015c00b1c090036008804b001a009e056812102ce225413e400d80220904005800f009602340068167012a028469582630635003e008823304623624670400dab663e4a005cf7f0022012c03e8107013e0034005816502ce003c013812100be2254117825701c609f403c8d151a01009e03e816500e2059c0259185004e0bc4023930b2bca05fc68a84bd2685009e03e8f4b0dc6016c00881452dde11bc1b4400f801e3bf2005c00f1dfa01f4008800b03aa067456f400b820e01f409a800b001a3dfc04f80270096) (q (ReplayFast.packedGroup 6 0x1c02b95d9219500a60008029013e23f400b80010052435c00c80e1119a21f402b809108f635fc03c835b151605f41c1807114c1027e000802911fa0f5c00b4091800200a486b84b9017a006402b8a3b24ae23f40d58017219602843be88c7109a28e2014c001012212e405e80a3013e000425c80bd0146006402b8a39005211dc42290cd1b2d028e000801900ae0df431180912196234c425838308b20dc405180a921fa366454595c314bd02a600083711496366453e40a38002028c0e4833b14b9028e0008a61224a29fa050c001012212e405e809f86e20df451b83830c4644945194013a28a004a048c001003212e405e80cf00ae024405080a3000212e405e8a3121ae027a048c001003212e405e810b01221244b0a978f01520e3c21b95b123f61692054c0010152127425c80bd013f28ec20b809e8153000400c80cf00ae028e23d95c52d8102460008019097202f408580cf0122028c24e80a920020dc420b84231516570c53e40a98002028c24e84b9017a28e4211809e8147000406784b9017a028400084b9017a006402b809f08463ae451c409f800211f400c80570caa12ea048c001097202f4067809f012202860008019019e015c24d87230f4e25f4518409f800212e405e849d01230e0c0008a331e7e297a02cc50302f1010e1808178806f1be40c584d680570c1415283568053000451887af147100660c28565033a006401e8029045e494492b40298002006401e8009003608cc2358621019635846ad85ff0a1a138c2948753257a050c01b88a91aa5006e000803d0aca00240ce838d26de532c07e82e10085006600080190012006c25c8029257a036c25c837100c900a60ce80930f5200ac048401980120d9430b80010482005c2b2819d003212dcb62831e803300048a280050036139c1348101003200041a78367146d006e00d825f000201641cc801b2bf61034513803314c612c426b80290eea07645468869086a59f4b51921705ed00a602c84b10c42135c00d942f033a06146b090768037061400080590732006c0048a27013e005c03b83e7147a2a341168493071e10d41c69375258d006e000805907320024513801709621e0c2b292bd005200f403b83e7147a2a3411690c11b66006c2498510813f00041cc803314c5025600080311b9e00c439c81a31dcd01661cc8058811b58c4117808c80b3000404a8017013e29443388a97094201440f08a270362265c69c880b111201642fb409f812a014425b819d1325015620e8054812b097c00080510332289c26b8321121e470451e8725073e29ca046c19d0aca49440c24039800202342b2819d1bc2002417680cd071a4dbc2e792cf07a22cb427581010d5e00e2046c565033a378411680ed027e532a044c001182902166e4936e8097178c025407f833a25ea03dc4330acd01e629b84a680ef1224164407380e602a203ac177052101c600484b280df0904a9d404980620122013c009004d00960048024805308c401440698ec24dd2033c001006202f2032c00107a5017e000806f2a29016e1ad8451291d01662e5838c805b087c016810880ab031c228933480230004008404f873a1ce40ff8fbc8097000478583770362423c0d79625167d0126000805706122e4424492e911a21f4411d80cf1b16316caf48c9b268205f4004804909663094380804b1f323ea4b2780631ee64dec19b404b89220024ad481cb2a4e0e6c23383c88093002426b85371f3211e47cf4047800202da022c48b1ce5010e12083608073090496781210dca00e201dc6a90d3600240bb85650b5e01c4148813d09ce0e8c452826880730544090403780024a1c3ba8565033a167c2cd8b2d0fd6251c66c85cf256900d605a8186805f0004adb8580805b0c5c08140278002151c05c402580020f2a00dc19f1185004e113800100860bbc0624011914602ca007c0490dad003631984d70f390006009800d01d2059c0b2800f129216ac008802f0001004644a83c0801f0034074816702ca00d4009800f1d46503444a80a30f161ec2007c00d03ae003c00880011f1e1514149400f805e0036013804b0026001c00881ff0036059c006800f075200940168037036a113457191330f8e1c2c8d1850506ea00043a48f62806f00d4013801b001a004c00783a9004a00b40b2813324b207fc02580072bfa12c479b95270f521b1401b815d0e5e251201bc00d001e12c4a9386c700360594099925900260ea423787570429009601a801b02ca04cc0079259001a059c0ff80270096004c0038011133257f40f089e70646077c14384b102ea549c36186c7255a029422782bc801f003400d81650266059c01a8027002600444cc95fd0096168401281e113ce0c8c0ef8177050e12c4118817510e6003c39c8981025d0096008800d0036059c0258013000e009402280f305661a642a286610eae0002012c01b02ca0044006804b0026001c01285450b561bb431987511f1500960088999003605940938025046200342d0801309ea009c0b3810d000224441e081a913021c142e986630b521d44155400d80360594099812702ce00d401380130022266401b800d007200ec8ab91410d2e0d2c07b84f4807705940938167004e004c01d84351b0a0a14086403b8022004c013816702ca049c00681330096001c0d1802d07c6) (ReplayFast.packedGroup 6 0xf9c2148189135e2adc09c84dd006d003600180052aae003402b8b40801b430400180052aae407400681848023000c02b80108027000c217903a801b0b9c1e7832d02fa004c035806d001a0e3cb548409064a161a006c003000a003409c825f010e031c02f8f8f1e963bf420783d906bd004e196817d001a04e412f802d0412017a006c003000a0d4c008400b866a22649674005800a4514059400580ae002c12883bd2aae002c057801307ce12bc006803d000900365be849101ae22da005c0570016555c1de81e9172218cc391879f119a1f3402c8b53003a007c0b88873170e1074180800c803f2e44391879f119a21f42f0849f04823b8c0318ee0803b01645a981a3015a44940674013aaae2e1c3be81b100a9002e00e84af056a09740e7800b0e72018c248801f10e6004a00fc3bd03d202b4878400b856a0ef40f4801f0922008421a800a80430e3cad58924803f0ef40f495571a0601dc4f0401d803e0ef48e381e924ae3de4040919d12d6078c25b80cb003a15e439c401d803a124413f9694803b07a400e401f83d20ef492b91c71ef20204050401d88922ba47b340198482062c13780732051004602e8bba8017000c00980d2800b135c19086211f31000e1258011033e08b40338005001600640d7801d03aa000c010838d00ea4794283803a8007019c39a85651b6606bc2f1822d0496000c1c680691e0d000e191800313e1007600c85e300ce092c00e802b003e010a015c1af00430cb439c8f06803b00640be805a8033067c00c401b833e0baa00cc2eb0271002e0088067002a03341168067000e00541c6824b23ba00640b9807f01710016008806700160014003400b818e0044033824b0106002c2f181af1c0a037c77e400b80be1c4415c80c7003a006c0418d1d001606b4250861100f2565a00ec2091efd006e0a886eb1e950046010808b0022092c05781af00ae006c00e81e903fe013c7cb8f0b00ee07840118b80803b2e4403b872313c9006e313819d00660abc5a985cd023221e446380a280230c0404580210496020c008805f0e2208242f38151259e1bac00d80bb1c25006e04180c703d2006c10285c5009e243404e81a316da248404b8df08023031c0f4801d01c2020c26b804900360de410280cf09ae1d1c25a802b0c420044704408b8042022c0628747096a038c00385df01c1038e180800909ae188429b8f9881c302ac02f40c58042022c06a80af0e8e4af402b8ac10012186449197711f3d022e04580471575028e26590ef2ad644845c3817d053221cc5be408b8062033a044c38f011612c43c48307207e100a043c69906aa097c0a8805f89ae031c7c64049839a3eb2010c02100ae555c00380910091014604180c71c090086010824b00a2061407080870bce02243ba805f09ae0312044c0970b56087a043c1850aca4b3c94380890146021a070c747257a4b3c94386f30bfe3f0206bc10109ce09a2010c301004202ba067c057019d02ee39d80ba8157082407f405f8156017a04ec72305010066116825f0031017e02f8268802f027400b40018002035a04cc0010131037e000830e81b7056400b40d9a32a005a069c47f002d033e1a08016819b00040d940cb8002074a063c535002d03160a780168107020c00b40c180020e2a05ec569002d02e600080da816f0004ab040b38fda005a057c00102f102b600089ba815700044a340a9800245c2051c0012d4502860ab8016813f0004adb409780020b8204ac0012c910246b1280168113000435b4081800247f203dc001017101e608b801680ef16fc00b40718002042a032c081002d01761bf801680b30e1400b4057870e005a023c373002d010e044828a8053060400b401d802e000404180b91c09006e1bc8f8e800b08b400280198036061200bc001003a07fc01480430cee0c7400c82e90f12005c00a918d008e517c2d986cd0002006402b87230062001c02c87010d2601ec04a4059800201dc51940478002006402b8723003a07fc01480430cee0c4c018800705d21e2400b8627002a428401e9093008e417c2bd8e8b2f1e26eca968eed1cc6039c19f4047803208749bd853f0d46398c7fe907d05b242aa021c00100320074018800705d200a43c480170c4e1ddc00a81ff0aea5e5c34c810b03263a2c22d838a8053000400e82e90eee00540ff80190062001c01485752f2e1a6400080190216015c8cb8e8b119a011c3e6824280530b8c00ec001003a14dc30c8042803b0004014801900ae017451e8db5119e21bc466887d003a0004014805d00b22a3402180010052006402b8a3d077236d202cc0010052019451380090032015c02e8a3d1b6a23343e6887d00f202bc038817d03362444877805880f3000400c805700521c8c53186932dee025c54b4065800200a400c805700ba28f46da88cf10de233443e801d00020c0403b801680bb000400c805700521c8c0cf80bd000e01743cf88cd119e21f4437801d05d6005cb0190ef01622a3200ec0010032015c391801d0be1017630981d480a713740c580608053000403c80190052001c217805708fa432c1be88d111a6188c3e8884b00a654e451d83bd2a16293a029c0010032015c86588d10fa20df4311872300a60dc41c18029000e12e4a9c805d146e0ef4032405d8002570c1a8805d146501e600080190052))) (q (q (ReplayFast.packedGroup 5 0x54319800100223b0c6f8808300ca09045d388f51761006600a80011d79005600180150009005e00293c7000610a4002800105b60072000c00503fe07a400081a30022005c002400180220014000801781b6384a000c017000202bc002843303d256bc105963100960e64002400185ce07a4002848b2a26005c00095af06464314101804b015d000600d83bf000a122ca89801703d256bc191801f0002006200fc0050d4e00444c5867715c9006e002848b2a26005c0f481552b5e0004191801985ce000c00880bd02561a647378de903e23a0200bc019002e4d9404180111a4e05440828e528033005c1568005091607a400c95130036103c0a886eb127e46fc068401b8cea180c0684019800a005c0418011087e1c4426b8e60802f00440f480171ad209ba00bc011002e0134137401783d20062008c0170042006c00f8011002e008405381e9233a0066b67806e8023000c00b80210482004400f80050032008c2458045087e0f1c6ea846704fe33f417284c30506017402387a906ae2ed2010c01900423b2c00180050022006400f80170136029c2568021004a005600a8348804b122c022843f1baa119c0ff81bc8043001400a81e90042554c0d14021803e00140f4843f002a068a00fc00505d200140088019003e0b6c0068025004207fc0018ef1215e1c043144021803e008400881e9005e00340138019015e001416d848b142e09dc0ff8767008202dc3ba804a8047000c00282db002218cc00c81e9006a3b8a010c0170482003200fc1e9013e001401f80150341006600c8017003e5dc43af8f350315007e0028019018612949e2873880330ba40024017800a00540018011002e07a404c80190816017c0a882f31a4e0f1c00ed557167900660018011002e07a403d800500322cf421f805f08f23d9a00cc32100fa0f1200bc00303d202640088321073a10a405a87391dc63b5c19284d71dcd004e00280c9002e024402c8b4e80230014254963117e203240f481ff05d200343018093033a18340278013012a008c1f8913d0021004e17192a1002307fc06483990d324bf40608e8a801b0cac002c0570006006400680050c66555c5a08be9017e08b403b879f119a21f402c8bab003a102c009838f275e004487785dd0272194406c8089177500460018005003a004c02c8bab003205f44398010803b000c002800d017e0064aab8b410c66470437c80b1000602fc3cf88cd10fa2fa487785e100a604e200cc003001a0014319955700ae2d045e98be9085206244d783e700ee137403080190271003600180052aae003400e8b3d13462d0200ec05700060014006863317a6) (ReplayFast.packedGroup 3 0x20c00884d7018e134c2f38e4a80270034008801304820142009c00b0002004400281e903c207fc06e400f80220282005c005094a000416d8011002a2fc4b1894e3039e097400b80130036079401e80a10152003c038891900320bfc2a2800a8037004c0028015002e1ce4b18800105b600440f4843907da006c008922f0141004e00b8005002a538c252825d2c6208bc0f4848d2bfe13041f68d2b003a4bc4239832704d2004a00ec739000a000416d801103d2006e7a180a4803310c439c800500020b6c0474013809e004a00bd3c70009005600293c7002e001400c8439002a000c002800105b6016459b40158006)) (q (ReplayFast.packedGroup 2 0x4002800300ae2fa456a806701222d02002c00100620354003808d0002000c06a832b048200c400280070072011c5674005800200c406a832b0482135c0638007033a1dd42b280ab01090006005800500020b6c0f4800d00262fc4b18801104823de4007839901010046006803d000a004cb18800d0c02) (ReplayFast.packedGroup 0 0x802900050006001800106c9000e0008003000a015c56a8009030a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41359 : (runProg 6 (evenMask 217) (s41359,get4 s41359 0) p41359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s41359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7578,(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z4567,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1408,Z5317,Z1408,Z1408⟩,⟨Z2224,(R (R Z6783 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z158,Z3713,(R Z7797 u104 104),Z158⟩,⟨Z921,Z4815,Z921,Z921⟩,⟨(R u29 Z1506 29),Z5533,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2473,Z6987,Z2473,Z2473⟩⟩,⟨⟨Z292,Z4015,Z292,Z292⟩,⟨Z1042,Z4966,Z1042,Z1042⟩,⟨(R Z1791 u39 39),Z6078,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7301 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z462,Z4216,Z462,Z462⟩,⟨(R u24 Z1218 24),Z5118,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z1945 u46 46),Z6394,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u127 Z3037 127),(R (R Z7454 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R Z7689 u104 104),(R u65 Z31 65)⟩,⟨(R Z614 u80 80),Z4737,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z5357,Z1425,Z1425⟩,⟨Z2249,Z6811,Z2249,Z2249⟩⟩,⟨⟨Z180,Z3761,(R Z7826 u64 64),Z180⟩,⟨Z962,Z4849,Z962,Z962⟩,⟨(R u29 Z1565 29),Z5608,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z7082,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4070,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1111 24),Z4997,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1826,(R Z6158 u58 58),Z1826,Z1826⟩,⟨Z2734,(R Z7372 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z507 u106 106),Z4316,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1329 u58 58),Z5178,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z1975,Z6518,Z1975,Z1975⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R Z7472 u16 16) u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7736,(R u65 Z64 65)⟩,⟨(R Z718 u80 80),Z4759,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1451,Z5425,Z1451,Z1451⟩,⟨Z2286,Z6850,Z2286,Z2286⟩⟩,⟨⟨(R u1 Z207 1),Z3864,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z993,Z4910,Z993,Z993⟩,⟨(R (R Z1653 u80 80) u88 88),Z5711,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4126,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1149 24),Z5062,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1847,Z6254,Z1847,Z1847⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7407 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z542,Z4352,Z542,Z542⟩,⟨Z1354,Z5216,Z1354,Z1354⟩,⟨(R u56 Z2047 56),(R Z6590 u58 58),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3319,Z7494,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R Z7763 u58 58),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4787,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z6873 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z269,Z3980,Z269,Z269⟩,⟨Z1009,Z4938,Z1009,Z1009⟩,⟨(R u42 Z1729 42),(R Z5998 u104 104),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2590 49),Z7273,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4155,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z5090,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z1879 45),(R (R Z6326 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2927 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z561,Z4447,Z561,Z561⟩,⟨Z1384,Z5249,Z1384,Z1384⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6674,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3372,Z7534,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7606 u104 104),(R u65 Z19 65)⟩,⟨Z593,Z4572,Z593,Z593⟩,⟨Z1412,Z5327,Z1412,Z1412⟩,⟨(R Z2236 u111 111),(R (R Z6787 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z164,Z3719,(R Z7804 u104 104),Z164⟩,⟨Z926,Z4821,Z926,Z926⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5546,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z7021 u64 64),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z296,Z4028,Z296,Z296⟩,⟨(R u93 Z1077 93),Z4970,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z6106,Z1800,Z1800⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7305 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u42 Z475 42),Z4232,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u24 Z1222 24),Z5128,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R Z1950 u46 46),(R Z6418 u104 104),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u127 Z3044 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R Z7705 u104 104),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4741,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1429 60),Z5368,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u42 Z2253 42),Z6829,(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z184,Z3774,Z7833,Z184⟩,⟨Z970,Z4859,Z970,Z970⟩,⟨(R u93 Z1582 93),Z5620,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2515 113),Z7088,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z331,Z4083,Z331,Z331⟩,⟨Z1128,Z5007,Z1128,Z1128⟩,⟨Z1830,Z6190,Z1830,Z1830⟩,⟨(R u62 Z2754 62),Z7379,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z511 u106 106),Z4326,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1336,Z5196,Z1336,Z1336⟩,⟨(R u103 Z2019 103),Z6542,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3242 127),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R Z7742 u104 104),(R u65 Z68 65)⟩,⟨Z722,Z4769,Z722,Z722⟩,⟨(R Z1462 u124 124),Z5433,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2293 u124 124),(R Z6856 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z997,Z4916,Z997,Z997⟩,⟨(R (R Z1657 u80 80) u88 88),Z5738,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4132,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1160,Z5068,Z1160,Z1160⟩,⟨Z1854,Z6270,Z1854,Z1854⟩,⟨(R u56 Z2843 56),(R (R Z7412 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z546,Z4383,Z546,Z546⟩,⟨Z1358,Z5224,Z1358,Z1358⟩,⟨(R Z2052 u39 39),(R Z6606 u104 104),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3328,Z7499,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z7771 u104 104),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4793,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),Z5476,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z277,Z3988,Z277,Z277⟩,⟨Z1023,Z4942,Z1023,Z1023⟩,⟨Z1754,Z6014,Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R Z7282 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨(R u24 Z1206 24),Z5096,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2939 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z565,Z4474,Z565,Z565⟩,⟨Z1391,Z5259,Z1391,Z1391⟩,⟨Z2198,Z6726,Z2198,Z2198⟩,⟨Z3384,Z7546,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7612,(R u65 Z23 65)⟩,⟨Z600,Z4603,Z600,Z600⟩,⟨(R u60 Z1417 60),Z5335,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2241 u111 111),(R (R Z6791 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z172,Z3735,(R (R Z7809 u58 58) u104 104),Z172⟩,⟨Z932,Z4829,Z932,Z932⟩,⟨(R u93 Z1531 93),Z5587,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),(R Z7045 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z300,Z4051,Z300,Z300⟩,⟨Z1091,Z4980,Z1091,Z1091⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨(R (R Z2679 u120 120) u124 124),Z7311,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z486,Z4256,Z486,Z486⟩,⟨(R u93 Z1286 93),Z5139,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6434,Z1967,Z1967⟩,⟨(R u60 Z3062 60),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,Z7723,(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4751,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1433 60),Z5384,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u42 Z2257 42),(R Z6840 u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z188,Z3830,(R Z7843 u58 58),Z188⟩,⟨Z984,Z4871,Z984,Z984⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5658,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2519 113),(R Z7145 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4099,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1141,Z5023,Z1141,Z1141⟩,⟨Z1834,Z6206,Z1834,Z1834⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7398 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z522,Z4332,Z522,Z522⟩,⟨Z1344,Z5202,Z1344,Z1344⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z6558 u58 58),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z87,Z3633,(R (R Z7747 u64 64) u104 104),Z87⟩,⟨(R Z747 u16 16),Z4773,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1468 29),Z5443,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),(R (R Z6860 u58 58) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z255,Z3878,Z255,Z255⟩,⟨(R u24 Z1001 24),Z4924,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5802,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z7208,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4138,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1192,Z5076,Z1192,Z1192⟩,⟨Z1864,(R (R Z6309 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7419 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z551,Z4388,Z551,Z551⟩,⟨Z1365,Z5230,Z1365,Z1365⟩,⟨(R u109 Z2122 109),(R Z6622 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3337,Z7515,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,Z7776,(R u65 Z125 65)⟩,⟨Z883,Z4801,Z883,Z883⟩,⟨(R u93 Z1496 93),Z5511,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z284,Z3994,Z284,Z284⟩,⟨Z1030,Z4952,Z1030,Z1030⟩,⟨Z1761,(R (R Z6042 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u113 Z2614 113),(R (R Z7291 u58 58) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5104,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7446 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z573,Z4515,Z573,Z573⟩,⟨Z1396,Z5271,Z1396,Z1396⟩,⟨Z2209,(R (R Z6749 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3422,Z7550,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7620 u58 58),(R u65 Z27 65)⟩,⟨Z607,Z4733,Z607,Z607⟩,⟨Z1421,Z5347,Z1421,Z1421⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z6803 u58 58),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨Z176,Z3756,Z7818,Z176⟩,⟨Z941,Z4839,Z941,Z941⟩,⟨(R u29 Z1554 29),Z5598,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z314,Z4060,Z314,Z314⟩,⟨(R u24 Z1099 24),Z4986,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1822,Z6142,Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R Z7345 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,Z4276,Z497,Z497⟩,⟨(R u93 Z1299 93),Z5151,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1971 u104 104),Z6498,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R (R Z7731 u58 58) u64 64),(R u1 Z44 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4755,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1444,Z5419,Z1444,Z1444⟩,⟨(R u60 Z2262 60),(R Z6845 u58 58),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z192,Z3859,Z192,Z192⟩,⟨Z989,Z4906,Z989,Z989⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4104,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1145 u88 88),Z5058,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1838,(R (R Z6234 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z531,Z4345,Z531,Z531⟩,⟨Z1348,Z5210,Z1348,Z1348⟩,⟨Z2043,Z6574,Z2043,Z2043⟩,⟨(R u127 Z3300 127),(R (R Z7484 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z7754,(R u1 Z91 1)⟩,⟨(R Z771 u80 80),Z4779,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1475 29),Z5454,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),(R Z6868 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z263,Z3975,Z263,Z263⟩,⟨Z1005,Z4928,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7265 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4146,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1197 u88 88),Z5082,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1868,(R (R (R Z6317 u16 16) u80 80) u104 104),Z1868,Z1868⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7434 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z557,Z4426,Z557,Z557⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6650 u64 64),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3352,Z7524,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,Z7782,(R u65 Z129 65)⟩,⟨Z906,Z4807,Z906,Z906⟩,⟨(R u29 Z1502 29),Z5522,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6940 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z288,Z4007,Z288,Z288⟩,⟨(R Z1037 u88 88),Z4956,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1786 u39 39),Z6062,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2628,(R (R Z7297 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z452 65),Z4207,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5110,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1936,Z6374,Z1936,Z1936⟩,⟨(R u60 Z3003 60),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z580,Z4536,Z580,Z580⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨Z2213,Z6772,Z2213,Z2213⟩,⟨Z3434,(R Z7556 u64 64),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R Z7580 u104 104),(R u1 Z8 1)⟩,⟨Z589,Z4568,Z589,Z589⟩,⟨Z1409,Z5318,Z1409,Z1409⟩,⟨Z2225,(R (R Z6784 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z159,Z3715,(R (R Z7800 u58 58) u104 104),Z159⟩,⟨Z922,Z4816,Z922,Z922⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5536,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z7009 u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨Z293,Z4016,Z293,Z293⟩,⟨(R u29 Z1044 29),Z4967,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z6082,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2648 60),(R (R Z7302 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u42 Z466 42),Z4219,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5121,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R Z1946 u46 46),Z6406,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u127 Z3038 127),(R (R Z7455 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7690,(R u65 Z32 65)⟩,⟨(R Z616 u80 80),Z4738,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1426 60),Z5358,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2250 60),Z6813,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z181,Z3762,(R Z7827 u58 58),Z181⟩,⟨Z967,Z4850,Z967,Z967⟩,⟨(R u29 Z1567 29),Z5611,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z7084,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z4077,Z328,Z328⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1827,(R (R Z6174 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7373 u104 104),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z508 u106 106),Z4318,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R Z1330 u58 58),Z5193,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R Z1976 u104 104),Z6534,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R Z7738 u58 58),(R u65 Z65 65)⟩,⟨(R Z719 u80 80),Z4762,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1453,Z5426,Z1453,Z1453⟩,⟨(R (R Z2289 u106 106) u124 124),Z6851,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z994 24),Z4911,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1654 u88 88),Z5712,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z4128,Z347,Z347⟩,⟨(R u24 Z1154 24),Z5063,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1848,Z6258,Z1848,Z1848⟩,⟨(R u127 Z2831 127),(R (R (R Z7408 u16 16) u58 58) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z543,Z4374,Z543,Z543⟩,⟨Z1355,Z5217,Z1355,Z1355⟩,⟨Z2048,Z6594,Z2048,Z2048⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R Z7765 u64 64),(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4788,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z5467,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z6877 u64 64),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z270,Z3983,Z270,Z270⟩,⟨Z1017,Z4939,Z1017,Z1017⟩,⟨Z1735,Z6002,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z7275 u58 58),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4156,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1203 24),Z5091,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z1880 45),(R (R Z6329 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2928 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z562,Z4450,Z562,Z562⟩,⟨Z1385,Z5252,Z1385,Z1385⟩,⟨Z2189,(R Z6690 u58 58),Z2189,Z2189⟩,⟨Z3373,(R Z7536 u58 58),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R (R Z7609 u58 58) u104 104),(R u65 Z20 65)⟩,⟨Z594,Z4599,Z594,Z594⟩,⟨Z1413,Z5329,Z1413,Z1413⟩,⟨(R Z2237 u111 111),(R (R Z6788 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z165,Z3722,(R (R Z7805 u58 58) u104 104),Z165⟩,⟨Z927,Z4826,Z927,Z927⟩,⟨(R u93 Z1527 93),Z5553,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R Z7030 u64 64),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z297,Z4031,Z297,Z297⟩,⟨(R u93 Z1082 93),Z4973,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),(R (R Z6110 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u42 Z477 42),Z4235,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1254,Z5129,Z1254,Z1254⟩,⟨Z1956,Z6422,Z1956,Z1956⟩,⟨(R Z3049 u124 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7706 u104 104),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4742,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1430,Z5373,Z1430,Z1430⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6830,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨Z185,Z3823,(R Z7836 u64 64),Z185⟩,⟨Z979,Z4862,Z979,Z979⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5638,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2516 113),(R Z7092 u58 58),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z332,Z4084,Z332,Z332⟩,⟨Z1131,Z5012,Z1131,Z1131⟩,⟨Z1831,Z6194,Z1831,Z1831⟩,⟨Z2770,(R Z7380 u58 58),Z2770,Z2770⟩⟩,⟨⟨Z512,Z4327,Z512,Z512⟩,⟨Z1337,Z5197,Z1337,Z1337⟩,⟨(R u103 Z2022 103),Z6546,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3244 127),(R (R Z7477 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R Z7743 u104 104),(R u65 Z69 65)⟩,⟨Z724,Z4770,Z724,Z724⟩,⟨(R Z1463 u124 124),Z5434,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6857 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z998,Z4921,Z998,Z998⟩,⟨(R (R Z1658 u80 80) u88 88),Z5755,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R (R Z7199 u16 16) u58 58) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z4134,Z357,Z357⟩,⟨Z1186,Z5073,Z1186,Z1186⟩,⟨Z1858,(R (R Z6294 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z547,Z4384,Z547,Z547⟩,⟨Z1359,Z5225,Z1359,Z1359⟩,⟨Z2083,(R Z6610 u104 104),Z2083,Z2083⟩,⟨Z3331,(R Z7500 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R Z7772 u104 104),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4794,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),Z5494,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6909 u104 104),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z281,Z3990,Z281,Z281⟩,⟨Z1024,Z4943,Z1024,Z1024⟩,⟨Z1757,Z6030,Z1757,Z1757⟩,⟨(R u113 Z2605 113),(R Z7284 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4171,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1207 24),Z5097,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2942 u125 125),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z567,Z4477,Z567,Z567⟩,⟨Z1392,Z5262,Z1392,Z1392⟩,⟨Z2199,Z6729,Z2199,Z2199⟩,⟨Z3385,Z7547,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7613,(R u65 Z24 65)⟩,⟨Z601,Z4604,Z601,Z601⟩,⟨Z1418,Z5341,Z1418,Z1418⟩,⟨Z2242,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z173,Z3737,(R (R Z7811 u64 64) u104 104),Z173⟩,⟨Z933,Z4832,Z933,Z933⟩,⟨(R u93 Z1532 93),Z5589,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2498 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z302,Z4052,Z302,Z302⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1819,Z6130,Z1819,Z1819⟩,⟨(R (R Z2680 u120 120) u124 124),Z7314,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z488,Z4258,Z488,Z488⟩,⟨(R u93 Z1287 93),Z5142,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R Z6438 u58 58),Z1968,Z1968⟩,⟨(R u60 Z3072 60),(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R Z7724 u58 58),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4752,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,Z5385,Z1440,Z1440⟩,⟨(R u60 (R u42 Z2258 42) 60),Z6841,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨Z189,Z3852,(R Z7845 u64 64),Z189⟩,⟨Z985,Z4889,Z985,Z985⟩,⟨(R u93 Z1593 93),Z5663,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R (R Z7171 u58 58) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4100,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1142 u88 88),Z5024,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1835,Z6210,Z1835,Z1835⟩,⟨(R Z2783 u120 120),(R (R Z7400 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z524,Z4334,Z524,Z524⟩,⟨Z1345,Z5203,Z1345,Z1345⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6562,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7481 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z7748,Z88⟩,⟨(R Z748 u16 16),Z4774,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1469 29),Z5444,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2308 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z256,Z3879,Z256,Z256⟩,⟨(R u24 Z1002 24),Z4925,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5954,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z7210,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4139,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1193,Z5077,Z1193,Z1193⟩,⟨(R Z1865 u104 104),(R (R Z6310 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 Z2852 56),(R (R (R Z7420 u16 16) u58 58) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z554,Z4402,Z554,Z554⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨(R u109 Z2128 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3339,Z7516,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3689,Z7777,(R u65 Z126 65)⟩,⟨Z894,Z4802,Z894,Z894⟩,⟨(R (R u93 Z1499 93) u125 125),Z5512,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2435,(R (R Z6935 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z285,Z3996,Z285,Z285⟩,⟨Z1031,Z4953,Z1031,Z1031⟩,⟨(R Z1762 u106 106),Z6046,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2615 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4195,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5105,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1925,Z6358,Z1925,Z1925⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7447 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z574,Z4519,Z574,Z574⟩,⟨Z1400,Z5272,Z1400,Z1400⟩,⟨Z2210,(R Z6756 u104 104),Z2210,Z2210⟩,⟨Z3427,(R Z7551 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7622 u64 64),(R u65 Z28 65)⟩,⟨Z611,Z4734,Z611,Z611⟩,⟨(R u60 Z1422 60),Z5352,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u42 Z2246 42),Z6808,(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z177,Z3758,(R Z7820 u58 58),Z177⟩,⟨Z957,Z4840,Z957,Z957⟩,⟨(R u29 Z1555 29),Z5599,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z317,Z4062,Z317,Z317⟩,⟨Z1101,Z4991,Z1101,Z1101⟩,⟨Z1823,Z6146,Z1823,Z1823⟩,⟨(R u113 Z2720 113),Z7346,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4280,Z499,Z499⟩,⟨Z1304,Z5152,Z1304,Z1304⟩,⟨(R Z1972 u104 104),(R Z6502 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z7733 u104 104),(R u1 Z45 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4756,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1445,Z5420,Z1445,Z1445⟩,⟨Z2273,(R Z6847 u64 64),Z2273,Z2273⟩⟩,⟨⟨Z193,Z3860,Z193,Z193⟩,⟨(R u24 Z990 24),Z4907,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5675,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z343,Z4122,Z343,Z343⟩,⟨Z1146,Z5059,Z1146,Z1146⟩,⟨Z1839,Z6238,Z1839,Z1839⟩,⟨Z2787,(R (R Z7404 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z536,Z4348,Z536,Z536⟩,⟨Z1349,Z5211,Z1349,Z1349⟩,⟨(R u56 Z2044 56),Z6578,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z7486 u16 16) u58 58) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7758 u64 64),(R u1 Z92 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4784,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1477 29),Z5455,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6869,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z265,Z3976,Z265,Z265⟩,⟨(R u24 Z1006 24),Z4931,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5974,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7268 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,⟨(R Z1198 u88 88),Z5083,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1869 u104 104),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z558,Z4427,Z558,Z558⟩,⟨Z1381,Z5242,Z1381,Z1381⟩,⟨(R (R u42 Z2158 42) u46 46),Z6654,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3353,Z7525,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7786 u64 64),(R u65 Z130 65)⟩,⟨Z907,Z4808,Z907,Z907⟩,⟨(R u29 Z1503 29),Z5523,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6941 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z289,Z4011,Z289,Z289⟩,⟨(R Z1038 u88 88),Z4957,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1787 u39 39),Z6066,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7298 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨(R u24 Z1215 24),Z5115,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨(R u60 Z3008 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z581,Z4553,Z581,Z581⟩,⟨Z1404,Z5313,Z1404,Z1404⟩,⟨Z2217,(R (R Z6779 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3437,(R Z7558 u58 58),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3458,Z7582,(R u1 Z9 1)⟩,⟨(R Z590 u16 16),Z4569,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1410,Z5321,Z1410,Z1410⟩,⟨Z2229,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2229,Z2229⟩⟩,⟨⟨Z162,Z3716,(R (R Z7802 u64 64) u104 104),Z162⟩,⟨Z923,Z4817,Z923,Z923⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z7011 u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z294,Z4025,Z294,Z294⟩,⟨(R u93 Z1070 93),Z4968,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1797 103),Z6086,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2664,(R (R Z7303 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z471,Z4220,Z471,Z471⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5122,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z1948 u46 46),Z6410,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u127 Z3042 127),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R Z7697 u104 104),(R u65 Z34 65)⟩,⟨(R Z617 u80 80),Z4739,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,Z5364,Z1427,Z1427⟩,⟨Z2251,(R Z6815 u58 58),Z2251,Z2251⟩⟩,⟨⟨Z182,Z3763,(R Z7830 u58 58),Z182⟩,⟨Z968,Z4853,Z968,Z968⟩,⟨(R u93 Z1580 93),Z5612,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z7085,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z329,Z4079,Z329,Z329⟩,⟨Z1120,Z5003,Z1120,Z1120⟩,⟨Z1828,Z6178,Z1828,Z1828⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7376 u64 64) u104 104),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z509 u106 106),Z4319,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R Z1333 u58 58),Z5194,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u103 Z2015 103),(R Z6537 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7474 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7740 u64 64),(R u65 Z66 65)⟩,⟨(R Z720 u80 80),Z4763,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1456,Z5431,Z1456,Z1456⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6853 u58 58),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z995 24),Z4912,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1655 u80 80),Z5719,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,⟨(R u24 Z1155 24),Z5064,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1852,(R Z6262 u104 104),Z1852,Z1852⟩,⟨(R u103 Z2832 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z544,Z4378,Z544,Z544⟩,⟨Z1356,Z5222,Z1356,Z1356⟩,⟨(R u56 Z2049 56),(R Z6598 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3325,Z7496,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R Z7769 u104 104),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4789,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1487 93),Z5468,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R (R Z6882 u58 58) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z275,Z3984,Z275,Z275⟩,⟨Z1018,Z4940,Z1018,Z1018⟩,⟨Z1750,Z6006,Z1750,Z1750⟩,⟨(R u113 Z2602 113),Z7278,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4166,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1204 24),Z5092,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6330 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2933 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z563,Z4451,Z563,Z563⟩,⟨Z1388,Z5253,Z1388,Z1388⟩,⟨Z2191,(R (R Z6716 u16 16) u80 80),Z2191,Z2191⟩,⟨Z3375,Z7537,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7610 u104 104),(R u65 Z21 65)⟩,⟨Z595,Z4600,Z595,Z595⟩,⟨Z1414,Z5330,Z1414,Z1414⟩,⟨(R Z2238 u111 111),(R (R Z6789 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z166,Z3724,(R (R Z7807 u64 64) u104 104),Z166⟩,⟨Z930,Z4827,Z930,Z930⟩,⟨(R u93 Z1528 93),Z5554,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z298,Z4032,Z298,Z298⟩,⟨(R u93 Z1083 93),Z4974,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z6114,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u120 120),Z7307,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u42 Z478 42),Z4236,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u29 Z1255 29),Z5133,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,⟨(R u60 Z3060 60),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,(R Z7715 u58 58),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4745,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1431 60),Z5376,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u42 Z2255 42),(R Z6831 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z186,Z3827,(R Z7840 u58 58),Z186⟩,⟨Z980,Z4863,Z980,Z980⟩,⟨(R u93 Z1590 93),Z5653,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z7093,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4087,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1139,Z5015,Z1139,Z1139⟩,⟨Z1832,Z6198,Z1832,Z1832⟩,⟨Z2779,Z7383,Z2779,Z2779⟩⟩,⟨⟨Z518,Z4330,Z518,Z518⟩,⟨Z1342,Z5198,Z1342,Z1342⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6550,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u127 Z3246 127),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R Z7744 u104 104),(R u65 Z70 65)⟩,⟨(R Z745 u16 16),Z4771,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1464 u124 124),Z5437,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2302 45),(R Z6858 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5756,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u24 Z359 24),Z4135,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1187,Z5074,Z1187,Z1187⟩,⟨Z1859,(R (R Z6298 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u56 Z2846 56),(R (R Z7416 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z548,Z4386,Z548,Z548⟩,⟨Z1360,Z5226,Z1360,Z1360⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6614 u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z3333,Z7512,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R (R Z7773 u58 58) u104 104),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4799,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z5509,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6925,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z282,Z3991,Z282,Z282⟩,⟨Z1025,Z4946,Z1025,Z1025⟩,⟨(R Z1759 u106 106),Z6034,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2612 113),(R Z7286 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,Z4172,Z429,Z429⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5102,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7444 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z568,Z4495,Z568,Z568⟩,⟨Z1394,Z5263,Z1394,Z1394⟩,⟨Z2204,(R (R Z6733 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3388,Z7548,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R Z7615 u58 58),(R u65 Z25 65)⟩,⟨Z605,Z4675,Z605,Z605⟩,⟨Z1419,Z5343,Z1419,Z1419⟩,⟨(R u42 Z2243 42),Z6799,(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z174,Z3738,(R (R Z7812 u58 58) u104 104),Z174⟩,⟨Z934,Z4833,Z934,Z934⟩,⟨(R u93 Z1534 93),Z5592,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z305,Z4055,Z305,Z305⟩,⟨(R u24 Z1096 24),Z4982,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1820,Z6134,Z1820,Z1820⟩,⟨(R u113 Z2708 113),Z7318,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z491,Z4262,Z491,Z491⟩,⟨(R u93 Z1292 93),Z5143,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6442,Z1969,Z1969⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7726 u64 64),(R u1 Z42 1)⟩,⟨Z671,Z4753,Z671,Z671⟩,⟨Z1441,Z5403,Z1441,Z1441⟩,⟨(R u60 Z2259 60),Z6842,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z190,Z3854,(R (R Z7852 u58 58) u64 64),Z190⟩,⟨Z986,Z4904,Z986,Z986⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5666,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2522,(R (R Z7173 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z340,Z4101,Z340,Z340⟩,⟨(R Z1143 u88 88),Z5042,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1836,Z6218,Z1836,Z1836⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7401 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z529,Z4335,Z529,Z529⟩,⟨Z1346,Z5208,Z1346,Z1346⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z6566 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7751 u58 58),(R u1 Z89 1)⟩,⟨Z750,Z4775,Z750,Z750⟩,⟨(R u29 Z1471 29),Z5445,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6863,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,⟨Z1003,Z4926,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5958,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2574,(R Z7219 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z366,Z4142,Z366,Z366⟩,⟨(R Z1195 u88 88),Z5078,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z6313 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7421 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z555,Z4403,Z555,Z555⟩,⟨Z1369,Z5237,Z1369,Z1369⟩,⟨(R Z2133 u106 106),Z6630,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3341,Z7520,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R Z7779 u58 58),(R u65 Z127 65)⟩,⟨Z904,Z4803,Z904,Z904⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨Z2440,(R (R Z6936 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z286,Z3999,Z286,Z286⟩,⟨Z1035,Z4954,Z1035,Z1035⟩,⟨(R Z1763 u106 106),Z6050,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4203,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1212 24),Z5106,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1930,Z6362,Z1930,Z1930⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7448 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z575,Z4531,Z575,Z575⟩,⟨Z1401,Z5279,Z1401,Z1401⟩,⟨Z2211,(R (R Z6764 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3432,Z7553,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,(R (R Z7631 u58 58) u64 64),(R u65 Z29 65)⟩,⟨(R Z612 u80 80),Z4735,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1423 60),Z5353,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2247,Z6809,Z2247,Z2247⟩⟩,⟨⟨Z178,Z3759,(R Z7822 u64 64),Z178⟩,⟨Z959,Z4843,Z959,Z959⟩,⟨(R u29 Z1556 29),Z5602,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z321,Z4066,Z321,Z321⟩,⟨(R u24 Z1107 24),Z4993,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1824,Z6150,Z1824,Z1824⟩,⟨(R u113 Z2726 113),(R Z7354 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z502,Z4296,Z502,Z502⟩,⟨Z1307,Z5159,Z1307,Z1307⟩,⟨(R Z1973 u104 104),Z6506,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7734,(R u65 Z62 65)⟩,⟨(R Z696 u46 46),Z4757,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1447,Z5421,Z1447,Z1447⟩,⟨Z2275,(R Z6848 u104 104),Z2275,Z2275⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z991,Z4908,Z991,Z991⟩,⟨Z1639,Z5693,Z1639,Z1639⟩,⟨(R u49 Z2529 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4123,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1147 u88 88),Z5060,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1840,Z6242,Z1840,Z1840⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7405 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z539,Z4350,Z539,Z539⟩,⟨Z1352,Z5212,Z1352,Z1352⟩,⟨Z2045,Z6582,Z2045,Z2045⟩,⟨Z3317,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,(R Z7760 u58 58),(R u1 Z99 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4785,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5458,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6870,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z267,Z3978,Z267,Z267⟩,⟨(R u24 Z1007 24),Z4932,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7269 u58 58) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4151,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1199 u88 88),Z5088,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1870 u104 104),(R (R Z6321 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2907 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z559,Z4433,Z559,Z559⟩,⟨Z1382,Z5247,Z1382,Z1382⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6658,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3357,Z7532,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7790 u64 64),Z141⟩,⟨Z908,Z4813,Z908,Z908⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5527,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6944 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z290,Z4012,Z290,Z290⟩,⟨(R Z1040 u88 88),Z4960,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1788 u39 39),(R Z6070 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z459,Z4214,Z459,Z459⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5116,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1940,Z6382,Z1940,Z1940⟩,⟨(R u60 Z3009 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z585,Z4555,Z585,Z585⟩,⟨Z1406,Z5314,Z1406,Z1406⟩,⟨Z2219,(R (R Z6780 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3451,(R Z7560 u64 64),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R Z7605 u104 104),(R u1 Z18 1)⟩,⟨(R Z591 u16 16),Z4571,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1411,Z5322,Z1411,Z1411⟩,⟨Z2235,(R (R Z6786 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z163,Z3718,(R Z7803 u104 104),Z163⟩,⟨Z924,Z4820,Z924,Z924⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5542,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7015 u64 64) u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z295,Z4027,Z295,Z295⟩,⟨(R u93 Z1076 93),Z4969,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1798 103),(R Z6090 u58 58),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2670,(R (R (R Z7304 u16 16) u58 58) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u42 Z472 42),Z4231,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5127,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z1949 u46 46),Z6414,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u127 Z3043 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7698,Z35⟩,⟨(R u45 (R u29 Z628 29) 45),Z4740,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1428 60),Z5367,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2252 60),(R Z6817 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z183,Z3764,(R (R Z7831 u58 58) u64 64),Z183⟩,⟨Z969,Z4854,Z969,Z969⟩,⟨(R u93 Z1581 93),Z5619,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z7086,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4082,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1127,Z5006,Z1127,Z1127⟩,⟨Z1829,Z6182,Z1829,Z1829⟩,⟨(R u56 Z2750 56),Z7378,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z510 u106 106),Z4322,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1335,Z5195,Z1335,Z1335⟩,⟨(R u103 Z2016 103),(R Z6538 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R (R Z7475 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R Z7741 u104 104),(R u65 Z67 65)⟩,⟨(R Z721 u80 80),Z4768,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1461 u124 124),Z5432,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6855 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z996 24),Z4915,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5720,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z4131,Z354,Z354⟩,⟨(R u24 Z1158 24),Z5067,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1853,Z6266,Z1853,Z1853⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z545,Z4382,Z545,Z545⟩,⟨Z1357,Z5223,Z1357,Z1357⟩,⟨(R u56 Z2050 56),(R Z6602 u104 104),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3326,(R Z7498 u58 58),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R Z7770 u104 104),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4790,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1489 93),Z5475,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z276,Z3986,Z276,Z276⟩,⟨Z1019,Z4941,Z1019,Z1019⟩,⟨Z1751,Z6010,Z1751,Z1751⟩,⟨(R u113 Z2603 113),(R Z7280 u58 58),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4167,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5093,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z1905 109),(R (R Z6334 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,Z4452,Z564,Z564⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨Z2197,(R Z6723 u104 104),Z2197,Z2197⟩,⟨Z3382,(R Z7538 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R (R Z7611 u64 64) u104 104),(R u65 Z22 65)⟩,⟨Z599,Z4602,Z599,Z599⟩,⟨Z1416,Z5334,Z1416,Z1416⟩,⟨(R Z2240 u111 111),(R (R (R Z6790 u16 16) u58 58) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z167,Z3733,(R Z7808 u104 104),Z167⟩,⟨Z931,Z4828,Z931,Z931⟩,⟨(R u93 Z1529 93),Z5572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2494 49),Z7039,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z299,Z4050,Z299,Z299⟩,⟨(R u93 Z1088 93),Z4979,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,Z6118,Z1815,Z1815⟩,⟨(R Z2678 u124 124),Z7309,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u42 Z479 42),Z4254,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u93 Z1281 93),Z5138,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z6430,Z1960,Z1960⟩,⟨(R u60 Z3061 60),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3570,(R Z7720 u58 58),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4746,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1432 60),Z5377,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6839,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z187,Z3829,(R (R Z7841 u58 58) u64 64),Z187⟩,⟨Z983,Z4870,Z983,Z983⟩,⟨(R u93 Z1591 93),Z5654,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z7120 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,⟨Z1140,Z5016,Z1140,Z1140⟩,⟨Z1833,(R Z6202 u104 104),Z1833,Z1833⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7387 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z519,Z4331,Z519,Z519⟩,⟨Z1343,Z5199,Z1343,Z1343⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6554,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u127 Z3255 127),(R (R Z7479 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R (R Z7745 u58 58) u104 104),(R u65 Z71 65)⟩,⟨(R Z746 u16 16),Z4772,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1465 u124 124),Z5438,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2303 45),(R Z6859 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨(R u24 Z1000 24),Z4923,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5774,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z4136,Z360,Z360⟩,⟨Z1190,Z5075,Z1190,Z1190⟩,⟨Z1860,(R (R Z6306 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7417 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z550,Z4387,Z550,Z550⟩,⟨Z1362,Z5229,Z1362,Z1362⟩,⟨(R u109 Z2121 109),(R (R Z6618 u58 58) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3335,Z7513,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R (R Z7775 u64 64) u104 104),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4800,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),Z5510,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6927,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z283,Z3992,Z283,Z283⟩,⟨Z1029,Z4947,Z1029,Z1029⟩,⟨(R Z1760 u106 106),Z6038,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2613 113),(R Z7287 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1209 24),Z5103,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z1917 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z569,Z4496,Z569,Z569⟩,⟨Z1395,Z5268,Z1395,Z1395⟩,⟨Z2207,Z6737,Z2207,Z2207⟩,⟨Z3408,(R Z7549 u58 58),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7617 u64 64),(R u65 Z26 65)⟩,⟨Z606,Z4676,Z606,Z606⟩,⟨(R u60 Z1420 60),Z5346,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u42 Z2244 42),Z6801,(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z175,Z3739,(R (R (R Z7816 u58 58) u64 64) u104 104),Z175⟩,⟨Z936,Z4838,Z936,Z936⟩,⟨Z1553,Z5593,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z4056,Z308,Z308⟩,⟨(R u24 Z1098 24),Z4985,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1821,(R Z6138 u104 104),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R Z7324 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,Z4274,Z496,Z496⟩,⟨(R u93 Z1293 93),Z5148,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1970,Z6494,Z1970,Z1970⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R Z7730 u58 58),(R u1 Z43 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4754,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1442,Z5418,Z1442,Z1442⟩,⟨(R u60 Z2261 60),Z6843,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z191,Z3858,Z191,Z191⟩,⟨Z988,Z4905,Z988,Z988⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5667,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2525 49),(R Z7180 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4103,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1144 u88 88),Z5057,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1837,(R Z6222 u58 58),Z1837,Z1837⟩,⟨(R Z2785 u126 126),(R (R Z7402 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z530,Z4336,Z530,Z530⟩,⟨Z1347,Z5209,Z1347,Z1347⟩,⟨(R u56 Z2042 56),(R Z6570 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z7483 u16 16) u58 58) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7753 u64 64),(R u1 Z90 1)⟩,⟨Z767,Z4778,Z767,Z767⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6864,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z262,Z3973,Z262,Z262⟩,⟨Z1004,Z4927,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7245 u58 58),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4143,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1196 u88 88),Z5079,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z6314 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z556,Z4404,Z556,Z556⟩,⟨Z1370,Z5238,Z1370,Z1370⟩,⟨(R u42 Z2151 42),Z6638,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3351,Z7522,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3696,(R Z7781 u64 64),(R u65 Z128 65)⟩,⟨Z905,Z4804,Z905,Z905⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z4002,Z287,Z287⟩,⟨(R Z1036 u88 88),Z4955,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1765,Z6058,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1213 24),Z5109,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1931,Z6366,Z1931,Z1931⟩,⟨Z2999,(R (R Z7449 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z579,Z4535,Z579,Z579⟩,⟨Z1402,Z5280,Z1402,Z1402⟩,⟨Z2212,(R Z6771 u104 104),Z2212,Z2212⟩,⟨Z3433,(R Z7554 u58 58),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,Z7688,(R u65 Z30 65)⟩,⟨(R Z613 u80 80),Z4736,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,Z5354,Z1424,Z1424⟩,⟨(R u60 Z2248 60),(R Z6810 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z179,Z3760,(R Z7824 u58 58),Z179⟩,⟨Z960,Z4844,Z960,Z960⟩,⟨(R u29 Z1564 29),Z5603,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4069,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1108 24),Z4996,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1825,Z6154,Z1825,Z1825⟩,⟨(R Z2731 u125 125),(R Z7370 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z506,Z4314,Z506,Z506⟩,⟨Z1321,Z5160,Z1321,Z1321⟩,⟨(R Z1974 u104 104),Z6510,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R (R Z7471 u16 16) u58 58) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z7735,(R u65 Z63 65)⟩,⟨Z714,Z4758,Z714,Z714⟩,⟨Z1450,Z5422,Z1450,Z1450⟩,⟨Z2277,Z6849,Z2277,Z2277⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z992,Z4909,Z992,Z992⟩,⟨Z1645,Z5708,Z1645,Z1645⟩,⟨(R u49 Z2532 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4124,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1148,Z5061,Z1148,Z1148⟩,⟨Z1846,Z6250,Z1846,Z1846⟩,⟨(R u103 Z2829 103),(R (R Z7406 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z541,Z4351,Z541,Z541⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨(R u56 Z2046 56),Z6586,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3647,(R Z7762 u64 64),(R u1 Z100 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4786,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1484 93),Z5459,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z6871 u58 58),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z268,Z3979,Z268,Z268⟩,⟨(R u24 Z1008 24),Z4937,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u42 Z1723 42),Z5990,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2589 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4152,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1200,Z5089,Z1200,Z1200⟩,⟨Z1871,(R (R Z6322 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2921 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨Z1383,Z5248,Z1383,Z1383⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6670 u64 64),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z148,Z3712,(R (R Z7795 u58 58) u64 64),Z148⟩,⟨Z920,Z4814,Z920,Z920⟩,⟨(R u29 Z1505 29),Z5532,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z291,Z4013,Z291,Z291⟩,⟨(R Z1041 u88 88),Z4961,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7300 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z460,Z4215,Z460,Z460⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5117,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1943,Z6386,Z1943,Z1943⟩,⟨(R Z3025 u63 63),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z586 u16 16),Z4556,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1407,Z5316,Z1407,Z1407⟩,⟨Z2223,(R (R Z6782 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3452,(R (R Z7565 u58 58) u64 64),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41359 ok41359)
