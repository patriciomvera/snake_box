import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s17144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130512369261789222) (lf 57349) (lf 57349)) (lf 135801968418967) (lf 23623114832) (lf 3342691)) (node (node (lf 42333143932933) (lf 140754334695542) (lf 42333143932933) (lf 42333143932933)) (lf 581699) (lf 1941613) (lf 107213927071788)) (node (node (lf 14564139145) (lf 1153022670817132582) (lf 14564139145) (lf 14564139145)) (lf 128106595131529) (lf 139104664461525) (lf 100067638165556)) (node (lf 846771849111306380) (lf 119311307415701) (lf 3187075) (lf 1144030862041055260))) (node (node (node (lf 1089541) (lf 1130538758749208632) (lf 1089541) (lf 1089541)) (lf 12416639157) (lf 1990819) (lf 3441021)) (node (node (lf 5570224147) (lf 8560117987306438590472) (lf 5570224147) (lf 5570224147)) (lf 125908377247941) (lf 15906480301) (lf 109964249645128)) (node (node (lf 125906229436549) (lf 972891881070002232) (lf 125906229436549) (lf 125906229436549)) (lf 1679437) (lf 140204310421687) (lf 12214599734)) (node (lf 1071961176664260750) (lf 135804250415303) (lf 3293463) (lf 918844280381472840))) (node (node (node (lf 13221798021) (lf 1130537660177088582) (lf 13221798021) (lf 13221798021)) (lf 1126004373065187498) (lf 16443547845) (lf 13087703092)) (node (node (lf 47832446984199) (lf 972885281047347212) (lf 47832446984199) (lf 47832446984199)) (lf 127008023060679) (lf 140203773452463) (lf 12080021532)) (node (node (lf 2617548809) (lf 1062968272469459012) (lf 2617548809) (lf 2617548809)) (lf 61028331806791) (lf 206716105818168) (lf 139651399532616)) (node (lf 8929043885775664726162) (lf 778323) (lf 3375425) (lf 1130533257969762312))) (node (node (node (lf 13355835527) (lf 17181638779) (lf 13355835527) (lf 13355835527)) (lf 1564735) (lf 16040911015) (lf 16913031292)) (node (node (lf 12282159239) (lf 972868789983297572) (lf 12282159239) (lf 12282159239)) (lf 44535120437257) (lf 7986913395) (lf 116559775957036)) (node (node (lf 860169) (lf 1153056758496673872) (lf 860169) (lf 860169)) (lf 102158438002440724053245970) (lf 9445872513900345131196) (lf 14362083414)) (node (lf 134702859460773) (lf 16980353229) (lf 3162451) (lf 1130517865209397262)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130533259983028262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9076653869361651925142) (lf 106994141370981130044981282) (lf 3244399)) (node (node (lf 112711552835717) (lf 9002749773083725561864) (lf 112711552835717) (lf 112711552835717)) (lf 1630403) (lf 13429720636300764741676) (lf 1135002774548742190)) (node (node (lf 1279055281468424204) (lf 1153035864956862502) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 8560262142083443769540) (lf 1135041812513980628) (lf 12080234548)) (node (lf 8707709974640019669132) (lf 9002984002601856041108) (lf 3449251) (lf 9297978762848117375020))) (node (node (node (lf 1409392645) (lf 138003206406212) (lf 1409392645) (lf 1409392645)) (lf 1007679) (lf 7047258181) (lf 3383707)) (node (node (lf 29139004465171) (lf 972885280778911752) (lf 29139004465171) (lf 29139004465171)) (lf 7822338331541218279556) (lf 139104127393965) (lf 112163273048140)) (node (node (lf 1026919682161262724) (lf 140751985377336) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 59928820162573) (lf 140204310192311) (lf 13690830912)) (node (lf 4362461229) (lf 135804653068487) (lf 3490077) (lf 1130480481410842632))) (node (node (node (lf 4764803079) (lf 118761215451216) (lf 4764803079) (lf 4764803079)) (lf 4362575901) (lf 7047274567) (lf 1597504)) (node (node (lf 1252047979033059334) (lf 9076861010750892507148) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 963880284776317062) (lf 17248936169) (lf 13690830876)) (node (node (lf 860199) (lf 8560226107782356140102) (lf 860199) (lf 860199)) (lf 100948774286038799349235726) (lf 1040507) (lf 13690994764)) (node (lf 64325255864341) (lf 1810643) (lf 3547567) (lf 140754333794312))) (node (node (node (lf 1122313) (lf 1130537662458789992) (lf 1122313) (lf 1122313)) (lf 4228309039) (lf 1908841) (lf 107213926793244)) (node (node (lf 1237129) (lf 7674674287159932289060) (lf 1237129) (lf 1237129)) (lf 128106595147973) (lf 16577880275) (lf 139649520484396)) (node (node (lf 15772000427) (lf 140753998905462) (lf 15772000427) (lf 15772000427)) (lf 16309215443) (lf 14093884496544902529118) (lf 17046683744)) (node (lf 9002857885867424759956) (lf 6510338127) (lf 3359063) (lf 1130504671472320532)))) (node (node (node (node (lf 1597573) (lf 1130511270958104632) (lf 1597573) (lf 1597573)) (lf 1515577) (lf 1876163) (lf 3424633)) (node (node (lf 112161729912964) (lf 972868788104249352) (lf 112161729912964) (lf 112161729912964)) (lf 46734412161093) (lf 139104127639757) (lf 1135006073083625524)) (node (node (lf 319523) (lf 9076861025044543668262) (lf 319523) (lf 319523)) (lf 8560262142083443769480) (lf 1135041811574325428) (lf 138550545711156)) (node (lf 7449468943) (lf 65426781003847) (lf 3178761) (lf 9371765740242601426990))) (node (node (node (lf 9463472261) (lf 1130537660042870852) (lf 9463472261) (lf 9463472261)) (lf 1548459) (lf 7852564517) (lf 116561319460899)) (node (node (lf 12147925139) (lf 8560181037701221892104) (lf 12147925139) (lf 12147925139)) (lf 1630279) (lf 69826438094895) (lf 138551552344142)) (node (node (lf 88859811120685952352403462) (lf 1153056756886061112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 130306155323589) (lf 1144050111280234678) (lf 786496)) (node (lf 3691421747) (lf 9076770979996205891734) (lf 3309863) (lf 1130504670667014152))) (node (node (node (lf 4764917767) (lf 1130534362313244752) (lf 4764917767) (lf 4764917767)) (lf 8389107765) (lf 7986798631) (lf 639043)) (node (node (lf 1237127) (lf 9076861015148939018260) (lf 1237127) (lf 1237127)) (lf 1646665) (lf 15906709713) (lf 786460)) (node (node (lf 466981) (lf 1153049061244076102) (lf 466981) (lf 466981)) (lf 53331750412365) (lf 2056427) (lf 14362001486)) (node (lf 134702591025331) (lf 1827019) (lf 3293509) (lf 1130517865075179532))) (node (node (node (lf 109960357789828) (lf 1130537662727225452) (lf 109960357789828) (lf 109960357789828)) (lf 1564855) (lf 128108541542600) (lf 10939269148)) (node (node (lf 1220745) (lf 1044953871812460580) (lf 1220745) (lf 1220745)) (lf 128107668906183) (lf 8389566579) (lf 109962840309806)) (node (node (lf 8633859947400709554314) (lf 9076870070726705397868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 64327135043605) (lf 9445881521099734106334) (lf 1135001672419213340)) (node (lf 1499191) (lf 8523604047) (lf 3375457) (lf 1130533258775068692)))) (node (node (node (node (lf 1597575) (lf 1130531062167699512) (lf 1597575) (lf 1597575)) (lf 4362543159) (lf 1892547) (lf 3219847)) (node (node (lf 11745222791) (lf 7231952413996934955016) (lf 11745222791) (lf 11745222791)) (lf 117111747322053) (lf 15906676941) (lf 5235040320)) (node (node (lf 1466531) (lf 8560172056890246201400) (lf 1466531) (lf 1466531)) (lf 15772262603) (lf 8523800631) (lf 112162400469046)) (node (lf 131403384938639) (lf 12618104422856248672278) (lf 3178773) (lf 9371900852629469298742))) (node (node (node (lf 11074117765) (lf 138003206422598) (lf 11074117765) (lf 11074117765)) (lf 2056383) (lf 15638241445) (lf 13087637548)) (node (node (lf 14295408773) (lf 1044953869933412360) (lf 14295408773) (lf 14295408773)) (lf 98531217821735768226848834) (lf 17114718439) (lf 1135024762163740739)) (node (node (lf 1035927981061849222) (lf 972891881875308612) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8707800064226900869260) (lf 7986913337) (lf 13422411848)) (node (lf 16308936883) (lf 14564384981) (lf 3359031) (lf 118756382826504))) (node (node (node (lf 11208302727) (lf 138004280311912) (lf 11208302727) (lf 11208302727)) (lf 12685058221) (lf 15638257863) (lf 786467)) (node (node (lf 14429642887) (lf 1153035863883120662) (lf 14429642887) (lf 14429642887)) (lf 57729796874311) (lf 130857723298000) (lf 98967589650476)) (node (node (lf 7046897701) (lf 1108004269548552272) (lf 7046897701) (lf 7046897701)) (lf 14027432137) (lf 1711436586065690684) (lf 117661971955796)) (node (lf 103916265447589) (lf 2056395) (lf 3293511) (lf 1130538755796418572))) (node (node (node (lf 909820592747806859) (lf 1130538762373087342) (lf 909820592747806859) (lf 909820592747806859)) (lf 2089151) (lf 16040943819) (lf 138551552344092)) (node (node (lf 14564139157) (lf 9076861023945032040484) (lf 14564139157) (lf 14564139157)) (lf 128107132035269) (lf 68727329169461) (lf 117659421818926)) (node (lf 3020201997) (lf 134704738771155) (lf 9408965512754617893054) (lf 5235015708)) (node (lf 135802102669491) (lf 193520556818512) (lf 3514795) (lf 1130534358420930582))))) (node (node (node (node (node (lf 90117) (lf 1130517866820010022) (lf 90117) (lf 90117)) (lf 135802505322663) (lf 843877) (lf 3195245)) (node (node (lf 42334217805837) (lf 7674584199774221926408) (lf 42334217805837) (lf 42334217805837)) (lf 614467) (lf 68726792478797) (lf 1135001675037114412)) (node (node (lf 972878684649324680) (lf 7674728331454972461094) (lf 972878684649324680) (lf 972878684649324680)) (lf 128107668971721) (lf 139104664461493) (lf 12080119860)) (node (lf 1062952877763674276) (lf 9003002018649834406084) (lf 3260675) (lf 6715425585324827770924))) (node (node (node (lf 872488965) (lf 140754334187576) (lf 872488965) (lf 872488965)) (lf 12416630964) (lf 1597603) (lf 3506557)) (node (node (lf 12013723795) (lf 1153022668803866632) (lf 12013723795) (lf 12013723795)) (lf 117111747289221) (lf 139104127590605) (lf 112163272900684)) (node (node (lf 810742502000967812) (lf 8560226100085774745656) (lf 810742502000967812) (lf 810742502000967812)) (lf 59928551710733) (lf 135805995245751) (lf 138550679928886)) (node (lf 1071961176664227982) (lf 119311441649815) (lf 3375389) (lf 7822338331533634011208))) (node (node (node (lf 7231862348606289805445) (lf 1130538759688732742) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1548349) (lf 16443547813) (lf 524323)) (node (node (lf 1252030384766599174) (lf 972891878117212172) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 118210990497927) (lf 1144045712696983726) (lf 12214255644)) (node (node (lf 7046750245) (lf 140751985475652) (lf 7046750245) (lf 7046750245)) (lf 44535523106831) (lf 206716105719864) (lf 13690847308)) (node (lf 1482805) (lf 680011) (lf 3408193) (lf 1130534357481406472))) (node (node (node (lf 11208417415) (lf 17181925592) (lf 11208417415) (lf 11208417415)) (lf 4362592311) (lf 16577781959) (lf 17046986878)) (node (node (lf 14429642887) (lf 8560036937906308562980) (lf 14429642887) (lf 14429642887)) (lf 57729259970569) (lf 16577896691) (lf 117659287601196)) (node (node (lf 7046897673) (lf 140753059381352) (lf 7046897673) (lf 7046897673)) (lf 14430150867) (lf 9445872513900345000124) (lf 138552827412566)) (node (lf 134702322458773) (lf 138553297895628) (lf 3391829) (lf 1130534357884059662)))) (node (node (node (node (lf 1106053) (lf 1130534359494672422) (lf 1106053) (lf 1106053)) (lf 9076626847213796245654) (lf 1892581) (lf 3285391)) (node (node (lf 94567463469188) (lf 1153011673687425032) (lf 94567463469188) (lf 94567463469188)) (lf 1663171) (lf 16980484331) (lf 819754099167117364)) (node (node (lf 1237135) (lf 1044953871946678310) (lf 1237135) (lf 1237135)) (lf 7969930299079227113608) (lf 1135041812513980596) (lf 116560312827956)) (node (lf 1062952877763625100) (lf 9003002017000365523092) (lf 3514795) (lf 9371765739143089799212))) (node (node (node (lf 4630618117) (lf 1130531062973005892) (lf 4630618117) (lf 4630618117)) (lf 94905178124558540946620442) (lf 7852630117) (lf 3408255)) (node (node (lf 46732801187861) (lf 8560172030501967134728) (lf 46732801187861) (lf 46732801187861)) (lf 8412634141899923931268) (lf 9298226494919463764140) (lf 116561319460942)) (node (node (lf 8412526040113556504708) (lf 1153049060304551992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 59928551661581) (lf 135805189939383) (lf 639040)) (node (lf 532527) (lf 135804116066455) (lf 3522845) (lf 1130481580922486792))) (node (node (node (lf 1543626759) (lf 138003206504528) (lf 1543626759) (lf 1543626759)) (lf 8389140541) (lf 7047274535) (lf 13423370312)) (node (node (lf 1237139) (lf 9076861011850404134926) (lf 1237139) (lf 1237139)) (lf 1035937878814244998) (lf 16040927441) (lf 639004)) (node (node (lf 3825524745) (lf 1153035867104346182) (lf 3825524745) (lf 3825524745)) (lf 100949364644900102929465358) (lf 2072827) (lf 138552156323916)) (node (lf 93091568025198314593337380) (lf 1810635) (lf 3178821) (lf 1130484879725854732))) (node (node (node (lf 1188989884648439812) (lf 1130538761970434152) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 8523341879) (lf 860233) (lf 107214061027356)) (node (node (lf 1515671) (lf 8560118002699601379364) (lf 1515671) (lf 1515671)) (lf 119311039013063) (lf 16577880243) (lf 98967723868206)) (node (node (lf 11745452171) (lf 9076861061328427384936) (lf 11745452171) (lf 11745452171)) (lf 14430134419) (lf 14093884496544902398014) (lf 139654889193596)) (node (lf 9002839869819446395028) (lf 8523620447) (lf 3359067) (lf 1130517865612050452)))) (node (node (node (node (lf 1138823) (lf 1130512370469748792) (lf 1138823) (lf 1138823)) (lf 35737953558581) (lf 1876131) (lf 3449251)) (node (node (lf 1171471) (lf 8560036922513145774088) (lf 1171471) (lf 1171471)) (lf 97926681079912863791333380) (lf 139104127639725) (lf 1135006070465912884)) (node (node (lf 1351843) (lf 1153055656166457382) (lf 1351843) (lf 1351843)) (lf 8560262142083443753096) (lf 2023543) (lf 139650057355316)) (node (lf 61026049777679) (lf 65426780905495) (lf 3211529) (lf 900815588220796974))) (node (node (node (lf 11074084997) (lf 1130538759554515012) (lf 11074084997) (lf 11074084997)) (lf 2056381) (lf 15906709733) (lf 1335324)) (node (node (lf 14295408787) (lf 972891877848776712) (lf 14295408787) (lf 14295408787)) (lf 47834058006599) (lf 13503516619794991923246) (lf 139651063988302)) (node (node (lf 100617059360903) (lf 7674737355146901635140) (lf 100617059360903) (lf 100617059360903)) (lf 114912724033677) (lf 1112522164304265398) (lf 16912449600)) (node (lf 3691405331) (lf 9076798002144061472918) (lf 3326247) (lf 1130511267736879112))) (node (node (node (lf 4765048839) (lf 1130537660848177232) (lf 4765048839) (lf 4765048839)) (lf 4094009373) (lf 6912794663) (lf 1597518)) (node (node (lf 1499287) (lf 972867689532129302) (lf 1499287) (lf 1499287)) (lf 44535120453701) (lf 17248919761) (lf 16912449564)) (node (node (lf 303113) (lf 9076861042636729712710) (lf 303113) (lf 303113)) (lf 53331750412361) (lf 2072701) (lf 786510)) (node (lf 99517816152213) (lf 2056415) (lf 3162439) (lf 1130531059214909452))) (node (node (node (lf 9597722763) (lf 1130538762238869612) (lf 9597722763) (lf 9597722763)) (lf 17114325175) (lf 7449976939) (lf 112163272884252)) (node (node (lf 1515669) (lf 1108004266595762212) (lf 1515669) (lf 1515669)) (lf 119310502125705) (lf 8389566549) (lf 112161863598126)) (node (node (lf 1417261) (lf 1153056760375722092) (lf 1417261) (lf 1417261)) (lf 1531287650685304900) (lf 9445881521099734106302) (lf 918829986595848220)) (node (lf 65424767508519) (lf 17114587351) (lf 3408225) (lf 1130504671606538262)))) (node (node (node (node (lf 1204363) (lf 1130533261190987832) (lf 1204363) (lf 1204363)) (lf 466999) (lf 1990891) (lf 3375485)) (node (node (lf 95667109314694) (lf 7305739390291907379208) (lf 95667109314694) (lf 95667109314694)) (lf 125907840344261) (lf 15906676909) (lf 13086867520)) (node (node (lf 88255274414894044026257412) (lf 1153029269094957112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13758980235) (lf 7986667575) (lf 12214452278)) (node (lf 855780147877691534) (lf 12618104422856248573974) (lf 3195157) (lf 918844280247222336))) (node (node (node (lf 13221601413) (lf 1130531063107223622) (lf 13221601413) (lf 13221601413)) (lf 1466539) (lf 16443613413) (lf 11678277678)) (node (node (lf 14295670933) (lf 140751984984072) (lf 14295670933) (lf 14295670933)) (lf 98530627489893313900199942) (lf 16040911023) (lf 1144031966183538774)) (node (node (lf 8486322024707295297670) (lf 8560226106682844512324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854109071898132620) (lf 7986815033) (lf 116561655005256)) (node (lf 12282388627) (lf 14564384969) (lf 3359035) (lf 118756383612936))) (node (node (node (lf 13355786375) (lf 138004548747372) (lf 13355786375) (lf 13355786375)) (lf 16980091061) (lf 15638257831) (lf 786499)) (node (node (lf 14429905047) (lf 140751985098774) (lf 14429905047) (lf 14429905047)) (lf 44535120453641) (lf 140753462198480) (lf 11543248940)) (node (node (lf 7046733833) (lf 140751985573968) (lf 7046733833) (lf 7046733833)) (lf 14027423944) (lf 141304224719085) (lf 14227865684)) (node (lf 134702859493557) (lf 1126021967398977738) (lf 3359055) (lf 140754333827084))) (node (node (node (lf 1155085) (lf 140754334629998) (lf 1155085) (lf 1155085)) (lf 1441187619047702584) (lf 16040943787) (lf 810742501865848876)) (node (node (lf 1515657) (lf 1153055656032239652) (lf 1515657) (lf 1515657)) (lf 114912455598217) (lf 139104664576213) (lf 11677728814)) (node (lf 7315234853) (lf 121510599237829) (lf 17249067261) (lf 116553870213148)) (node (lf 101717107859607) (lf 193520556818512) (lf 3539297) (lf 140754334023716))))) (node (node (node (node (node (lf 90119) (lf 138003206160422) (lf 90119) (lf 90119)) (lf 135801968320663) (lf 876645) (lf 3244397)) (node (node (lf 9887797121270128132100) (lf 972867688592605192) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 680003) (lf 68726792429645) (lf 95662746656814)) (node (node (lf 237595) (lf 972891879862042662) (lf 237595) (lf 237595)) (lf 119311039013001) (lf 139104664330421) (lf 109963242962996)) (node (lf 1062944631225090188) (lf 8117540287063797563540) (lf 3293443) (lf 810742495222071340))) (node (node (node (lf 1409359877) (lf 1130512371275055172) (lf 1409359877) (lf 1409359877)) (lf 1007677) (lf 8929278100447367282850) (lf 3539325)) (node (node (lf 945853788350218387) (lf 7305793433487435923464) (lf 945853788350218387) (lf 945853788350218387)) (lf 125908377182341) (lf 139104127590573) (lf 954875284275494988)) (node (node (lf 1026919682631049378) (lf 1153035866164822072) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 59928820162629) (lf 140204310323415) (lf 139650191573046)) (node (lf 8781505959233624260750) (lf 135804250415255) (lf 3391773) (lf 1144031961552699470))) (node (node (node (lf 1105927) (lf 140750776918086) (lf 1105927) (lf 1105927)) (lf 4362575925) (lf 15369543845) (lf 1335360)) (node (node (lf 1252047976952643590) (lf 8707800028486463782924) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 127008023044231) (lf 16040960233) (lf 524316)) (node (node (lf 466983) (lf 1153049061109858372) (lf 466983) (lf 466983)) (lf 61028331806735) (lf 206715971502136) (lf 116561923440716)) (node (lf 31339638579221) (lf 12765696389844098957338) (lf 3506497) (lf 1130537656016338952))) (node (node (node (lf 13355901063) (lf 1130533264412213352) (lf 13355901063) (lf 13355901063)) (lf 4362592303) (lf 16577781927) (lf 17046683715)) (node (node (lf 14429905047) (lf 9002758795676143108132) (lf 14429905047) (lf 14429905047)) (lf 57729796874249) (lf 16443662547) (lf 11543511084)) (node (node (lf 11745468587) (lf 1108015265201700972) (lf 11745468587) (lf 11745468587)) (lf 16309199059) (lf 9445872513899808129212) (lf 139652339056726)) (node (lf 6936804533563976614036) (lf 1826911) (lf 3424597) (lf 140754333843470)))) (node (node (node (node (lf 1138821) (lf 1130537658029604902) (lf 1138821) (lf 1138821)) (lf 9076653869361651826838) (lf 1925349) (lf 3309935)) (node (node (lf 112159649513604) (lf 6789149491433807593480) (lf 112159649513604) (lf 112159649513604)) (lf 1728707) (lf 15906726093) (lf 819754092724666420)) (node (node (lf 122058542596238) (lf 140751985229862) (lf 122058542596238) (lf 122058542596238)) (lf 8560226109437932765320) (lf 1135041812513849524) (lf 117659824472116)) (node (lf 1433647) (lf 9003002018649834291348) (lf 3547567) (lf 900814488306450476))) (node (node (node (lf 2483200005) (lf 1130533261996294212) (lf 2483200005) (lf 2483200005)) (lf 1564861) (lf 7315693637) (lf 3506559)) (node (node (lf 10182836931262867980292) (lf 7674737322161552801800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8412670170696942895236) (lf 1957999) (lf 117660831105102)) (node (node (lf 1368103) (lf 9076861034940148318264) (lf 1368103) (lf 1368103)) (lf 114912724082885) (lf 1144050111280365782) (lf 14227767360)) (node (lf 532525) (lf 8191327264458147414166) (lf 3178789) (lf 1130485978969063432))) (node (node (node (lf 4764852231) (lf 1130531063778312272) (lf 4764852231) (lf 4764852231)) (lf 4094074925) (lf 7449927751) (lf 13691805772)) (node (node (lf 12282159251) (lf 972891878654083092) (lf 12282159251) (lf 12282159251)) (lf 8486466154191170060422) (lf 17248936145) (lf 14227767324)) (node (node (lf 7046897703) (lf 1044953874094161990) (lf 7046897703) (lf 7046897703)) (lf 100949364644899552838074382) (lf 2089211) (lf 139651667968076)) (node (lf 93091568025198314593337364) (lf 2056413) (lf 3195205) (lf 1130494775330652172))) (node (node (node (lf 13490004103) (lf 140754334580840) (lf 13490004103) (lf 13490004103)) (lf 8523341871) (lf 15638257865) (lf 107214463729692)) (node (node (lf 1777815) (lf 972886382169604132) (lf 1777815) (lf 1777815)) (lf 128107132035271) (lf 9224480056519836713138) (lf 100067235512366)) (node (node (lf 15772016811) (lf 1153055660595642472) (lf 15772016811) (lf 15772016811)) (lf 8929188018558074372242) (lf 14093884496544365527102) (lf 819749693805658140)) (node (lf 9002857884217955877012) (lf 6376054863) (lf 3391835) (lf 138003206012948)))) (node (node (node (node (lf 1204359) (lf 1130517868027969592) (lf 1204359) (lf 1204359)) (lf 3825655861) (lf 1925351) (lf 3539321)) (node (node (lf 9961593105863866925062) (lf 9002758780282980319240) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 97926681115941660810297348) (lf 130307900154029) (lf 954863182198366262)) (node (node (lf 1368227) (lf 7305793459875714990136) (lf 1368227) (lf 1368227)) (lf 1663051) (lf 7986896983) (lf 12214337590)) (node (lf 96218744414351) (lf 12618104422856248672326) (lf 3195149) (lf 954858784151945262))) (node (node (node (lf 13221568645) (lf 140754334285892) (lf 13221568645) (lf 13221568645)) (lf 1564851) (lf 16443580645) (lf 548892)) (node (node (lf 117110136283283) (lf 8560226073697495678984) (lf 117110136283283) (lf 117110136283283)) (lf 56630687948871) (lf 17114718443) (lf 116561319559252)) (node (node (lf 127005875364007) (lf 972886384317087812) (lf 127005875364007) (lf 127005875364007)) (lf 8707854109071898132676) (lf 1144050110474928310) (lf 17046683712)) (node (lf 12282405043) (lf 9076798001593970114710) (lf 3391797) (lf 1130512367248523272))) (node (node (node (lf 9597689991) (lf 1130538760359821392) (lf 9597689991) (lf 9597689991)) (lf 8389107757) (lf 16040927463) (lf 14228676692)) (node (node (lf 1761431) (lf 7231952421693516349462) (lf 1761431) (lf 1761431)) (lf 57729259987013) (lf 17248886993) (lf 17046683676)) (node (node (lf 860197) (lf 1044953874765250640) (lf 860197) (lf 860197)) (lf 53331750395977) (lf 1711436586065756268) (lf 16912449614)) (node (lf 134702322573477) (lf 1728715) (lf 3211591) (lf 1130534357749841932))) (node (node (node (lf 11476787339) (lf 140754334613612) (lf 11476787339) (lf 11476787339)) (lf 1564847) (lf 16040960235) (lf 116561319460892)) (node (node (lf 1777813) (lf 140751985213476) (lf 1777813) (lf 1777813)) (lf 128106595147913) (lf 8389566517) (lf 11677581358)) (node (node (lf 3020251149) (lf 1153056760912593012) (lf 3020251149) (lf 3020251149)) (lf 1531287650685304852) (lf 9445881521099733975230) (lf 95662746484764)) (node (lf 65424633159703) (lf 1827031) (lf 3440993) (lf 1130511268676403222)))) (node (node (node (node (lf 1597579) (lf 1130534360702631992) (lf 1597579) (lf 1597579)) (lf 4362543157) (lf 1925315) (lf 3391869)) (node (node (lf 1543675923) (lf 7674674271766769500168) (lf 1543675923) (lf 1543675923)) (lf 112713432342661) (lf 16980484301) (lf 138549404860480)) (node (node (lf 99517413499013) (lf 7674737348549831868472) (lf 99517413499013) (lf 99517413499013)) (lf 15772246155) (lf 69826975031351) (lf 116560447045686)) (node (lf 1071961176664260774) (lf 119311441748167) (lf 3211543) (lf 109956397858880))) (node (node (node (lf 11074183301) (lf 1130533262130511942) (lf 11074183301) (lf 11074183301)) (lf 2056371) (lf 15906676933) (lf 13087653934)) (node (node (lf 117110136283269) (lf 1153049057083326472) (lf 117110136283269) (lf 117110136283269)) (lf 98531217785703672605851654) (lf 17114718383) (lf 11543085084)) (node (node (lf 319525) (lf 9002947964452679057476) (lf 319525) (lf 319525)) (lf 8707854107422429315212) (lf 7852597305) (lf 13422559304)) (node (lf 16308953267) (lf 14564368585) (lf 3391803) (lf 138003205914632))) (node (node (node (lf 10134610055) (lf 138005085618292) (lf 10134610055) (lf 10134610055)) (lf 16980091053) (lf 16577847527) (lf 1597536)) (node (node (lf 12282159251) (lf 1153049058022850582) (lf 12282159251) (lf 12282159251)) (lf 57729259986953) (lf 140753462165712) (lf 112161729380396)) (node (node (lf 466953) (lf 1153049061915164752) (lf 466953) (lf 466953)) (lf 1728595) (lf 139104664527037) (lf 138552693194836)) (node (lf 101716973625493) (lf 14832804045) (lf 3178833) (lf 1130511268139532302))) (node (node (node (lf 24740957888523) (lf 1130538762775740532) (lf 24740957888523) (lf 24740957888523)) (lf 1597507) (lf 15772246187) (lf 878300894926897196)) (node (node (lf 1777801) (lf 7674674288259443916838) (lf 1777801) (lf 1777801)) (lf 128107668906181) (lf 139104664576181) (lf 138550143057966)) (node (lf 7315234829) (lf 134705007239381) (lf 17249059068) (lf 138546787123228)) (node (lf 135802102669479) (lf 23623114846) (lf 3162467) (lf 1130504672680280102))))) (node (node (node (node (node (lf 155655) (lf 1130531060959739942) (lf 155655) (lf 155655)) (lf 7010591510958326464662) (lf 876647) (lf 3309933)) (node (node (lf 112711552835723) (lf 8560027915313891016712) (lf 112711552835723) (lf 112711552835723)) (lf 1614019) (lf 68726792233005) (lf 107214061289518)) (node (node (lf 1279055281468424212) (lf 8560226090190170095654) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 128107132035209) (lf 134705544077493) (lf 112162266251316)) (node (lf 1062952877763674252) (lf 9003002018649834406036) (lf 3416479) (lf 9297969755648862617644))) (node (node (node (lf 4630585349) (lf 1130517868833275972) (lf 4630585349) (lf 4630585349)) (lf 516147) (lf 7315726437) (lf 3359103)) (node (node (lf 1220629) (lf 7674728314962298044424) (lf 1220629) (lf 1220629)) (lf 8412670172896167502018) (lf 130307497500845) (lf 963882483530252364)) (node (node (lf 1026915284114751620) (lf 1044953873154637880) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535388872717) (lf 140204310323383) (lf 13422362688)) (node (lf 385069) (lf 135804116164807) (lf 3440925) (lf 9372081013107238862932))) (node (node (node (lf 1543577607) (lf 140754334302278) (lf 1543577607) (lf 1543577607)) (lf 4362575917) (lf 1892455) (lf 548928)) (node (node (lf 1252047979033059346) (lf 1062968268711362572) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 1035945575462789314) (lf 17248936173) (lf 13422362652)) (node (node (lf 319497) (lf 972891882009526342) (lf 319497) (lf 319497)) (lf 61028197523471) (lf 1024123) (lf 117661435084876)) (node (lf 64324987412501) (lf 1827037) (lf 3522881) (lf 1130538755527983112))) (node (node (node (lf 13356032135) (lf 1130534363923857512) (lf 13356032135) (lf 13356032135)) (lf 8523358271) (lf 15503777959) (lf 17047249022)) (node (node (lf 1237141) (lf 1153012775078117412) (lf 1237141) (lf 1237141)) (lf 114912455614661) (lf 16443662515) (lf 138550008840236)) (node (node (lf 11611234443) (lf 140753864687732) (lf 11611234443) (lf 11611234443)) (lf 14295916691) (lf 9335178535360133824700) (lf 16912449632)) (node (lf 9002857885867424759972) (lf 6510338135) (lf 3539285) (lf 1130494775867523092)))) (node (node (node (node (lf 1204357) (lf 140754334040102) (lf 1204357) (lf 1204357)) (lf 9076653868811560468630) (lf 1990885) (lf 3252619)) (node (node (lf 112161729912970) (lf 7674593206973476683784) (lf 112161729912970) (lf 112161729912970)) (lf 1613893) (lf 15906726061) (lf 98966985769012)) (node (node (lf 303139) (lf 1153049059096592422) (lf 303139) (lf 303139)) (lf 8560262138234951729288) (lf 1103514964915290292) (lf 12080382004)) (node (lf 7449468967) (lf 1761367) (lf 3383707) (lf 1135001672419377196))) (node (node (node (lf 4630683653) (lf 1130534361507938372) (lf 4630683653) (lf 4630683653)) (lf 1548467) (lf 7852564549) (lf 3539327)) (node (node (lf 10182981059645083369476) (lf 972886380290555912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 8412670172895966150788) (lf 61030076637231) (lf 138546787237955)) (node (node (lf 3691372583) (lf 1153055657374416952) (lf 3691372583) (lf 3691372583)) (lf 121510062301381) (lf 1144050111280365750) (lf 14362001472)) (node (lf 1466419) (lf 9076798002144061571222) (lf 3162407) (lf 1130494775062216712))) (node (node (node (lf 2617434119) (lf 1130533262801600592) (lf 2617434119) (lf 2617434119)) (lf 4094074909) (lf 7986798663) (lf 1335374)) (node (node (lf 14429642899) (lf 140751985082388) (lf 14429642899) (lf 14429642899)) (lf 1035945575395639430) (lf 17248919785) (lf 14362001436)) (node (node (lf 7046750217) (lf 140751985492038) (lf 7046750217) (lf 7046750217)) (lf 1712209) (lf 2056435) (lf 14227767374)) (node (lf 101716973740197) (lf 1827027) (lf 3227973) (lf 1130504670935449612))) (node (node (node (lf 13490004101) (lf 1130534364192292972) (lf 13490004101) (lf 13490004101)) (lf 12819292335) (lf 15638241481) (lf 107214597963804)) (node (node (lf 14563860617) (lf 972891879727824932) (lf 14563860617) (lf 14563860617)) (lf 114912455614601) (lf 2007157) (lf 11677466670)) (node (node (lf 15771984011) (lf 1153056760107286632) (lf 15771984011) (lf 15771984011)) (lf 1744981) (lf 141304358953199) (lf 94562295316508)) (node (lf 9002857885867424645268) (lf 8523604055) (lf 3318163) (lf 1130531059751780372)))) (node (node (node (node (lf 1335431) (lf 138003206307896) (lf 1335431) (lf 1335431)) (lf 4362543159) (lf 1990887) (lf 3187075)) (node (node (lf 11745222795) (lf 1153012773199069192) (lf 11745222795) (lf 11745222795)) (lf 97926681115943859833552900) (lf 16980484325) (lf 1135007169977540662)) (node (node (lf 1400995) (lf 7674728341350577111096) (lf 1400995) (lf 1400995)) (lf 5302231115) (lf 8523800663) (lf 109963377180726)) (node (lf 131403384971407) (lf 12617996332616565440534) (lf 3162383) (lf 1135006070465888308))) (node (node (node (lf 10000375941) (lf 1130517868967493702) (lf 10000375941) (lf 10000375941)) (lf 1564843) (lf 15638241477) (lf 11544059948)) (node (node (lf 12147925125) (lf 1153035862943596552) (lf 12147925125) (lf 12147925125)) (lf 47834057990151) (lf 16040943791) (lf 1135023667417153620)) (node (node (lf 1035923583015338118) (lf 8560181070686570725444) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8117504253868195217548) (lf 7986913385) (lf 112163608428616)) (node (lf 12148170899) (lf 119311441764553) (lf 3424565) (lf 1130517864806744072))) (node (node (node (lf 10134560903) (lf 140754334384208) (lf 10134560903) (lf 10134560903)) (lf 8389107741) (lf 16577798375) (lf 14362894422)) (node (node (lf 12282159239) (lf 972891878788300822) (lf 12282159239) (lf 12282159239)) (lf 40136939708425) (lf 140753462198504) (lf 95669054717996)) (node (node (lf 3825508361) (lf 1062968273274765392) (lf 3825508361) (lf 3825508361)) (lf 1513254010252525640) (lf 1711436586065756220) (lf 17046683726)) (node (lf 134702322573461) (lf 2056403) (lf 3227975) (lf 1130537656284774412))) (node (node (node (lf 13624270987) (lf 1130537662861443182) (lf 13624270987) (lf 13624270987)) (lf 17114325167) (lf 15906726091) (lf 117660831105052)) (node (node (lf 14563844233) (lf 9003056033251550101540) (lf 14563844233) (lf 14563844233)) (lf 119311039013061) (lf 7852433461) (lf 116559910174766)) (node (lf 59926403964941) (lf 119311307530437) (lf 9445881521099197104318) (lf 109955995140124)) (node (lf 93696104730989123407855654) (lf 2089183) (lf 3490145) (lf 138003206029334)))) (node (node (node (node (lf 7158066364012550996100) (lf 1130537659237564472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 532537) (lf 1990851) (lf 3416479)) (node (node (lf 5570207763) (lf 972878683709046792) (lf 5570207763) (lf 5570207763)) (lf 117111478853765) (lf 16980484269) (lf 138546787147840)) (node (node (lf 125906229502117) (lf 8560181064089500958776) (lf 125906229502117) (lf 125906229502117)) (lf 1053954476615417994) (lf 140204310421719) (lf 117659958689846)) (node (lf 1071952929991475342) (lf 122610110881991) (lf 3277079) (lf 112155421147200))) (node (node (node (lf 13221666949) (lf 1130534361642156102) (lf 13221666949) (lf 13221666949)) (lf 2056363) (lf 15906676901) (lf 12080021539)) (node (node (lf 1237015) (lf 9076861008551869251592) (lf 1237015) (lf 1237015)) (lf 98531217821732469624815622) (lf 140203773485231) (lf 11677319196)) (node (node (lf 3825524773) (lf 1044953873959944260) (lf 3825524773) (lf 3825524773)) (lf 8707854109071898083468) (lf 206716105818216) (lf 138551887888456)) (node (lf 16308920467) (lf 119311374647496) (lf 3350935) (lf 1130531058946473992))) (node (node (node (lf 11208351879) (lf 138005219836022) (lf 11208351879) (lf 11208351879)) (lf 138551150149804) (lf 16040911047) (lf 16912769148)) (node (node (lf 14429642899) (lf 6789149506826970382372) (lf 14429642899) (lf 14429642899)) (lf 57729796874309) (lf 140753327947984) (lf 11543363628)) (node (node (lf 860217) (lf 9076861048134287851600) (lf 860217) (lf 860217)) (lf 5839167571) (lf 9445872513900345131228) (lf 139652204838996)) (node (lf 134702591025317) (lf 16980353237) (lf 3211601) (lf 1130512367651176462))) (node (node (node (lf 42333143932939) (lf 140754334679156) (lf 42333143932939) (lf 42333143932939)) (lf 565315) (lf 9224444023324234301610) (lf 94563235029036)) (node (node (lf 1777849) (lf 8560118003799113007142) (lf 1777849) (lf 1777849)) (lf 119310502109321) (lf 134706483601589) (lf 139649654702126)) (node (lf 130303739076749) (lf 134704738771141) (lf 3162371) (lf 139646433083420)) (node (lf 135801968418983) (lf 193520556818512) (lf 3309923) (lf 1130511269750145062))))))
set_option maxRecDepth 524288 in
private def p17144 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26561b7802f052923ce07e830891d7117c4db40b5816a0292471c42f0529237e22b84708f470e4c47946298e12087439546138c2623ac0a488de8c3f0dc43d14619870a185e1ea8336880714cc296827104570fdc0864079863601e20e2c29308060af20bac175038a08aa309c15f028a238a300c461026d17fe23289fe8bf304544df45f7850e28a22f7c28714190b3614082cc8bdb151c4f045eb8a9627aa2e4c3dd1329046e087811a82130414084429784fe0a5a098c11102610afe14082be8ad715242b545698a9215a22abc5470aad0aee14082ba8ab3151c2ac456d8a9215b22d5c5c90b5517862fc85f68b0b17bc2c245d98bde17622d0c5ef0b4116de30985b68b07187c2c1422b8c3e08aa1e2c629078916e631485b88b2b18642ca43618c2e0d822bfc6170afd102630084088b7b17fc20443c58bd60f122c1c5ed07890d862f08360845716f411540098b0600222bfc57f001116162c2800885eb013417a41ef851207ba095c113025527ee2a789fa93ef014c4fb45658a9615924ecc28713b10b2603282c893ab0a1c4ea44ed8a9e13b20b8c11702e115c62a685708aeb15342ba45778a9a15da09bc115026d0c7e145831e8253044c094412582260492093c113024d0aa614382a8855f0a1c157447f8aa211fa2b1c54b0ac515862a585608abf152c2af41c1823207021b6c28d06d9048e08981228acf152c2b34a2b84ae2632155c28705550a9e14382a69377018c4dd49d380c6274a4f1c27313c502462a6809093970a1c4e5498f87c2263a514c3330555062e065801e830b0614118818a944f016c4e14a1f88be270a106c2f305120e84106498184de26022dfc059136516ce2df85b29377045410289ba936704544d94a1986e617cc2f1c61f0bc50a5613f8294942f096c120413b80c60454102813a8f2f10ec50b41fb822a07ec3cb49b388ca28621d4c06713650e9e1d483a6942b0f741c349d787d6275a441c4730965180e30c86028c1f287c44145978c2e165a304c60f0c1123be0be842d06562882474c4371429220e47788e901fa220a474c15d11d128561c08a148b7718a42dd822a944b138c29642f5889a0d1c15e42cb8512116417a82ca871b04543cb438987120f241c642ad850e0ab2511c40f0a5928862398488943f03fc47743a7874e0f6a101c1ff0406090209cc1150271164e2c9806a943b176425985ef0c19286e0c784b2943307f409c4a15850e285250bc4e30ab614222e6c16d0481164e2c985cc942b00fc50a49d388b6274a50ac2fd0559284e005801908820dfc15643b387a20cd21d8c3b1079e0eca4dec067137928461dc8a0f86c60eba506c4e3088210924d4c44106fe27c2166c44f07260afa106c46300b60b32105c20b046a0832305c43508e10b1e14482c68b3f182c2cf41ef80c20b2a0f5c1ef045e07aa3cbc06713511e1e06a83f5075d1e163c3879704aa1e123c3c24b048a091c3c34511879a0f1c13985748a1b1444207850c825711140954a0b80e6022a504c4e30a15281e27184410a15281613782068a6b15342a5857c8a6314c420b85348277119409d4a038136059c03981889403060c0c58167011927fe297852d040a0eb24fec073011927ee1b284ec93f3045c0b3801e802f005c21249f788a60af614082bc93eb0a0402982be93e7045423084248ba7174c38884f30e15174e27a84f70eb9164e30c85928b23174c30b85908bcb184c2f249f1850e0bfc01a82ac8c3b10942a784e907b5161e30e858713df17cc1fe46118c4215042c4c5890c210a4e13f829285730a0415c49ed8c2e174a272c54f09ca0f6a4f5c5050ac527a606a89e787ea0432048c3f704f215da047c08f001a02424f2c3dd05320cda4f1c54d07e614a42ba45018a0213ec21249e184aa121c2ac49df8bee17e42e2456587c215924eec54b0ac61594271843b0849276e08980330886077c09449d9807e0aa2167c065059d275e1ff856d0757189c2f842cf85120eac23182ce93ab10dc15349d3822a07ec09c457384e615ca4e8c3dd067515e62a6857885930a2416449cf850e044c020801e939b0d8c1ed459b8c32166a4e5c44500820aaa2e8c5ef0ba10e8e271853285930e8c17582c893930bb44e3c4591385271614482c893870a2416549c188be119c0ce49bd851226f22aac5470aa926fe2a6813b08c211942bc49bd88ce0b2a4ddc465027126e608a813a817302cc05c801e8bb70f741c2458f87d20d242c785da936f0a2416749b5934a0ffa4d9c28908ce0b3a4d8c6290bb518163078604935f138c28449ad8a9615924d5c6190b9926a623381388bd318a42f449a78b4a17ca2c7c58f0be20ffa4d2c97d0be5268e1f0833c934316dc30985a68ae715342b9455789ea09442ab499f8b6e184c310499d82ca06724cdc40b0a5d26662c58622932f01ec2408990932b02f4151838c9317093c4c54993822e0464120499182ca061a4c7c54b04ba12a42b3498d8a8e155a4c5c54709ea155a4c4c5c704f5261e2e185a58c3e16922dac61f0b692616145828d07b5260e044811d031126060da85fd82ca09641204107820a041a2e3c97d0b8516be30b85ae8b1b16342e345818b0217f4204497f86c60e1a4bec61f0c39189e314862692f709640c145a98c4e18a42e0458b8b1616a24bcc1050492041a4bbc3190669) (q (ReplayFast.packedGroup 6 0x119402f813694ab095c08385ab14a90db61b683da961f09b45254b0d8b16220a2fec2750bf929f624d8a7c95af09d425e84c115ad2c2e194855895b3041c51580a715b104ee1fb827902752c26125898c960f14a42bc4b05891a22fa581c0bb03d52a6e12c8a9b03c928360da822114192c0613780d3147a09040ca822a93bb26144ee44c184ee13040ce88d388ca2ada09dc13b11a62ada2b2c49d0ac928fe1f88a3e8c5f2ab431740d981b20b0c1d84aff87920f5419e4afd817606dc5784afb81d208aa56ec11915b92be625e809095ef15644cc888295eb15440b48240831703440c54af380aa01c2578c0cb14992bbe0db85fc95d7095c575810695c302645704aed823a02dc0f54aeb933228aa4dcc35913712ba608e89fc95cf14240f44ae585320ce22fcc1eb067e0e2209dc13b0bf2017c11548d391a617e4031810c95c708ec11889be95c3025c00f4adf8162007a276c1b909d92b760db801e91e723cc1864aa187ba0a64550838295b701dc039833695b313bc0f64ab38a4e2aca56bc19d15a206824dfc993137e090256ac03914152b4e02f89b295a3017c09c4acf802e109400e809a959b03ac1154acb83720902564c40f081614ca563ca9b03d92b16120899302d21092561c0630bf12b065018ac100c20c42560c055140513a62748424957f01541154abd85320cd20b8c07502e12a8e14c8aa29577073c1204ab9895a2ade1fb82790af12ad626084248313073c0c44ab38a421092558c169117d2abe1318988955b163413d4aab9456029c2778388955312fc45f4aa784e20902552c16908fd2a8e1de838895430f5419a4a9f81760e2254ec1b501a6082254dc23b0311074e0e98188953306d45064a7d84b2047c53cc165030512de25b84bb0849275e2a489d694bf092c53c48e384e6297a011c2db00450d86142836087df094c53e426b84d60fba441c25702110e9601788e2840b0e9410242cd80a20b320c8c347089a0644441433f80820cfa095c0410255291613d898714f9147612b85a512fa041c5228a2a87df0fbc28e4a9787d60ff254ac3e707f92a4e1fe83ab875615aa548c3f704f215d251ec0d304e2081a0f3c259147a079a547c24b14712a362508186951712a42b2422b84f208aa00bc019002d2a2629483b482ff00e421f817f024d1e561b88794950f04040f449ff84ae1562035c06700d516564d983ae810b0cc40c34005864e0b4c015835713fe177c002859501092a1604186d69507106c255447588ea27ca540c43d05ee0cc4155460788b611c22e8c6070ba20a4a53fc45b026d17ae1ef825b0bd529f604181088933123424c842494f70a3414483ac94f326242ac40e38aa211e41ed40df81be038c00f4a7786b212741f08363076e0a64532838312ee140253ac363076e0e12539c28705160cd2538c49709161092537c4fd0a061092536c3eb142e0eac1fe4a6b86260c2c22c89b6942f09ac50b4a69934e0ff2533c9a707fd299623682c1061125261ea83d1075d24ee49d88b505ae25220d1c0610769067e0d18237033d298e4da85ec94c312f45304a5f8a52297a523c21d148d298613b857694bf036c1044a45814e291252ec6111455285e1f58a16826704cc5024a5b8b0a16f252cc49b091e1092525c3ef1495295e133856a94ab189451344f984a213e44c64a5382ca09dc0d0499f84a2267c4c64a51897a09dc0ce805f0341293e313856c949b0d9c05245e78b56179a30ac58d0c29292e28b856a94930d8c1d64a4789ee1502522c4ef03d107de09781f69487127c4d64a418bc20fe251fc4b10ad9267e4cf81cc947b08ec0c14a3989e62632513c4f314550de61bc83da87370acc1cd451d8a3a15aa50bc5190ad525ce2318a26824b10e40924971887225ae01981268a1f143c28481b5142d234e02f88d292cb018450f48e386e2238a2fbc44505ee17da300c05f0c01257e01c8126873f11141cf48f9807a23e24a9c03d0886078c094492d87760c4a2c8c44500820aba012c0250b2225ac264897288f711ec0b8439f80820ab21cec39f073a0f6a488c43705f217de01d85f690e710dc43948f98872232e0ee8128919302ec0f448bf863211fa17ac1b504110ba622c82e90c1500964b88a39117e00942c8896b11f2232c464803905e923e61688a39117e051c0a9891111f2116c468c43908e1232e2c8896b001628e445f814702a6244447c845b0872232c4af8965060611c2465ca39117e008c4a989c705e22592439c2e90555164651c8161117d01ae2338136804711340248023068201ac15e4025947222fc01282f582a623e2012ca39117e0bd44968025028e244217aca3902ba22fa012c971147222fc0b0802512d628f44af4025947222fc439816112d610e45178129008a019c02f81dd12a6232c46882db004a0bd4035c59100d528f626a89729477110c0944a3981fa259251bc3c7075d28d620589c2946709644c8497f817625fa067c0cf014928c621c8126945f116c21c8a2d827204dc0948981024d28a62228128867f111409342cb80b60b2a091c03302450ce619c83cb067d26e625084d891a7066423089b88c03066430047a38f46234a506c271041108162328205074527fe0158327038927ae1fe85830be507161ab85df0bba26ac4f681c493c3119409b41bd837a27ea4dfc16d0849) (ReplayFast.packedGroup 6 0x77c596419b8aa208fc11c854d08be25940cd84c28bef17dc540818697bf0b8441b8bdd89aa211a5edc4d50f912d962a8854f05122d925e9c4450a9e152c5e94bd98a9614dc5e1881f06fe105a5ebc999073d2f56195829297a70dfc2844bd185ba0b8c4124bcf90b20b743de4bcd908e2f2e41a82d70f912f261d68530977f2efc40b4bc781fa21625e2c81300a61ff25e1c53b102d2f062a8854f02260a1c2228424977f14ec42f4bbd907620ac16b87be976b01645c8400185a60c9421682bd00020a4a30bc3dd0c2e0e2a5c7c267176909be1378b8e886317841fe411b84322d72016c02d0862046a5abc1df16ad27d645d894f05b6256a477c45313e91746195802b0ba223ba317c62f14ad2eee1f5862d14ad2ee609f888e87070f541e5838287570fac1d5418984b208ec0c44bb787f226945154bb584962a5c44985f30bf625f42c68b090a7209ea5d9c1b504422322308c611161122fe122840113be2dc2248c491117d2ec61228b6e975f093c083478f84921e3a578c0b315e12aa60b68aa8947f09b451f41c585a607125d6c29f016a007a099c2490265293e1f58a4f07f91e46133826504c61e42272c3e309c92eae12981088f1f094c3c7413382660422067c0b1019d2ea61c08b2e93330dfc0f4491f933217b228ec5a5110601ec12c81870476147248cc0130016022a44dc4670849226644c82d5113522be0b0815d1153246416b891e807f00fc154436b86d622a445788b896472c8c45c814911212e9e1ea83cb070d2e9612981069483096c2b3462d948218b21d5c3ab07fd293e52785f097470fac52b4ba1835a1ba25cfc13d02a6223a462c11311892ba612c818315d2061a4ebc26713ad1e3e12b878e816b0d9c05a4b9b973e2e6c0bd4b9f8e8229b438b4a4584a629125aac49f16a92c5658a815d02c220625cec24902110dae1b5893f05ae2532462c117030522be16a88ae86d70b74171893482f71d341aa8740819f0dac067417982f605e446249d993960a9c4ec844103d5227e44f815d02be22e244fc89f02c2249a5cdc35514da1c62591c14702c2242a01fc041007d2c7e12c8b229527096c537856691270fac54941b7836e2ce2446cb1f112605240af888c91272c7c449814511410db61f08334836f06dc1b64a83881e2a0a1b6c23d03720db25c3cb87112204f44424b8782a6051c47040b5836e02d256fc43f12d5033e0db80ce86fb00d415541dd83ba2e1a1bcc37d06f12b1612c8ac4806f00dc56f4b99887a0a9a59cc0f501fe2ce25cbc0b700852e56124824704961dc25c9c05b172300cc0384b8f956615e25c6c03315e52aee0ec8aba9717042c0814ac7958e2e2c0a1815b11212e2e442814f11c12b1e47888b90282242a01fc259007600fc5634b89847608c40f641e784b2047c21a818303ce08ec07981ec970703541dd83ac96ff2e0c5bf4b879396077c1c44b7f96fe1bba20bc4170816142202ec05d00aa040a134ca8f049626220fbc26903ed2cd60f484e315cf2cd45734b858bc210025c1c1ab035a1b5a5c0c41f083214ca5bfc1a70db50806100810c96ef095c2d2897d1106156403d8b76934313dc4d04b2d8886142a100c241014708040514985801a2cb2274c98509d20f6a051c0a3038313ac0e04a0f87ea283a5bec24b0ab11876231861c951709745454b7b84ba09024d0c24f13422d7a254c98f095215bc2928ab10a012de603b831e892709e42a68993092626b200ac01b002a026a249c49316412dde240818496eb14a45084b4181120602064c2671681031e1228b70800f032400380c6934302ac4d04b73813604320e3c61b0b46093c08381c714552dc61338b6f843a09ea525c5c10c4e292a5b6c3f514212dae0bb85ba96d3034c1154b6789c614ba583c273160d073605584f703992d9622c8424965b002c04d447b84e22cb20e4c2570391065e0cb847a96c703c41894ae586b22b925b0cb4707aa27925afc24f0156041a5aec26304f52d6e2d281069453010451441c98b4a25f408381c914552d6603d8338934326840e64b57807228ea309c61316ae05540a988a096af05443094ab58af62be225fc4bf15692d5612d850507be159a5a9c0f10b992d4615180bd0bb52d3e1ee833d07aa0e2a2e6c5cd006607925a6c14d112d2d2e21c843503d5105620d84150a652d261db8363168f0a642ed4b45824207aa5a1c4650a65123626b84dd091a0d6a5a0c62f0ad92cfe08b8115033917360f28b35024d11862a885cc81c30d8c1db83dd05320e0a06ec0e101ba007a031c46100c6066a565c54f15952cf601b803903d511860d0819b08c204e24e6c3dd139911ee03a847a967713c42c0499b89c6266c2844b3983d22cd4272c4e50a11257e59a895f03c92cde4be8a38966b079422181e8954f06d45534b3387c212742b34b3181ca2c5a2e3c5c714552cbe1ee8334965b0fd4072810c965711942974b29836a238a0b8c17104812c1625a8b04964f0f1c1c24b2587ae0f341c24a79893e29e2589c455162504ce4c3827a81af035c0994b23847607540c14b218a962a4404883f708ba2772252c2590a0612942b04b1f82ba05840a388fe963b095c0834b1b85aa22b258cc897029222f258bc1b5040d2afe02b8abe95b3095c56c4b0d80f62c3257bc25715ed2c563d8815f0f7d2c4e22b85789623))) (q (q (ReplayFast.packedGroup 6 0x1142168325031a1f0c02480270b260a4a0c6c051064a120402c80f909a213640228551047e153c1198113087225c415d83430fc6061c09bc03313f9016607c84d100a20ac402c8341008a15442a783cd0a960f5c089813702fe10fc25581730322063452c86a10d460c34193815f0f9e17fc4ed838b03361f5c1b886aa831b01441a0817f01f213442a8854b087e12ac0b98191031a0c9c0af816102921f3c3d487cd13b611943eb85370fb106361a080f909a210fc15880450f420c241868033031a04a20c8c0050fa506361ec823307a60f342a5823d077a2ce209bc0f909a2014426c80598682113402285510a9e1534089843900b2109400b86b30d460c941938205032204dc0c682bd05720e3c28b8beb00490af61928011025201142a7854b0baa175c4d586090966101415e887112a614244ca819a857b152c3588045074a13cc0cd80bb0d55064611f8239101206740c7868680b30d0422d8439008a154411f854f0472044c23682bb064a0c9c1028809033a063c3c9405180b220ac028882d099e20d2028c0f9104e0b244178341059220bc226819100b220ac02282bf0c1a17644fb82bd0ffe014422d8ad101a61fd2164c1910c021ffc0a3814506090afe02c882b087203e426880450aa2153c08982bb057e111c22a845b105e1ffc2398a1a857f15442a7854b084a005c3588483106a1324417844d096606340c78a7f0ffd0aee3d086a3057d064602c882b01f2209c02287dd06860aec0c885d6857701342a7854d057a0aec223844f071e14b441941918c12064441784c9106901660af8161029220443d987ff00b226cc1644305902203ec3d942c98f5620ca15fc46d084900ae0158bd4852b133c42b420582fe133c3ed419b864a0c9c3f8817f0f9504b60b087c081f303e4096819b040a14f440b4205825a066c07c82c90a7a0c120cdc2c901f220c442c412d81f21fdc16480450a9e08e42a5854d047a04b44158859103221a4435844312a61fbc284802f06de0814432842d052a172c4f6819b100e052c47787bf071e12ba0cdc54b0886153c0cd420589a621b2096c12d0852109c225412d825a21740a6c44310ed04b607c812d12a6110c22480f90fee01142a7854b029a208440887e9005e14241b782950b9627b42d7820517d61fcc1c78051057d16be22482b1008a08e42a6823d178a1ff415f814f071e1ec4257c53101de081a0a6c163029a12bc07e87ae895f110c2a7854b01fa1f1c0cdc50907722faa096c15f103d03e63fb82c903362a0407c886910fa1fb4406814f02021f1207cc7f701f214d444040f983362a041648045025a07c407c87ee83e320ac21787ed100e014c229811105020f342a5854d07ae029c1b883a50716172c2d789ed10fe23bc4fb845d071e219c29881f1026212c42578b3b0f4d04b63f6812d02c204043d747ed8a9e153423281fd0a5d04b629a812d02021fb243fc54f0a9a14b4297838f03fa23bc403419b8fee0b2442f8859119616fc0cd47f790fe03fc164885910fe1fdc465c1610f7921fe164887f1786216243fc2c9106303f458a4305962a05241828bb50ff91fde4ed853710b91fb63e4814f101d17fe01e88ca859b21b429b887e859320c418182c9087201142ff88771052217416687ed11f214e440b42cd874a172c4f682cd0fee051c0ae880513a6205a2ffc83106060f5c16482b10a9e0f4c2a689110bfe051c402491189aa2202468cb3b0b9521de2a7854b12a62c94284483185921354468845b067b051c40742c997b600cc1838b8d106201c2022c2d1059221dc19e89cb008a244426a8bca9223244416d82d7104d24463db82d30f65011616482d1067a272c02288770f6a2f7c41244d187b20f3419b817f06690cf643b843905a2152c2a6847108aa0cf40bf84d1122215f426d44d190ee0cf40bf82c9008a0f641e6833509aa2f3219ec3d9079a2a3419f833709a20cf2546c23f04662a3243bc877059201141688233047a2ef441d8a29073e2f3c1bf8381146921de164804505a208cc11e887714520e7c05d8bd105ba2e4441c4bd1817621dc119823d0f7a2e461bf8a3581fe07a243bcbd10f6a0b543d942c985920154418c0570bef08e41e9810c85930b445c8404585a201145c982c8808b01145b285f710561eb65b28113088a226c5fa45f7808a0b943d6833f178220c429d853717b22a0442985f710b920c61e9828902260f342a883d9088a187419f885f0bee21523d6c54f0a9a20a43d58be710651eae29d853710222a0441845b390f214dc43b444b905a134c41a42c9822601143d9844507a60a241e6855107b218743e38b650f7e0b441cf87bd06fe14dc3e2404585920b8c089804511360b445c9840982921eba0cdc1491009011616482e305a2110c21f840b085209fc0f78a35008a0194033805b0f5a1ebc3de87c10f8a1eac225819b0f8611cc0c9840917d21f1a204c11109c207d420485b302610b265b282c9178e1efa5b2c11308722d92164c2e105a2213442c82c917e60e345fac147100d2fce5f48239047a26f41074bf1899a211a5f7c9f309b1226e2a8854f0512226a5f6c4cd0f9126661cf838113312fae2a7854d08ca14b25f4c54f0a9a2f9e23183a10a592f9629b885497c7210429b88428bef010411f82330bed2a062a7854b15012f86030809a9503) (ReplayFast.packedGroup 6 0x2f04012846508c600ac0114025800a2efc012403784ae26244ff40058006008c0008445079a0f5c4ed8004800700042c88445004627c40018037067d00960118001004a0c0417f8858804b008c001800114520cfc4e5839f004a02ec119823d03d226a401bc4a110b50096000839f1396008c22283d713b617fc0808a14804700040118025006e1eb40008bc11076116c026403782c200960008a29006e077c01187b50f8a2d9401287be806f008c0008445022600dc3da8b65113610243df40378046000402887ad02ba204a011c34f0aa20004143854f088a008c4f98bc108b6152c2a6857d09b9008e0228001178200dc020802308aa2fd2011c003028e2024405817f00461f32020c23f04721ebc3df8455033a1f0c1a0818f08da1e4a01bc1610811000e0008481050e11140018049006e1efc1a785510a9e05245f787ae806f000419f8481047e08cc0c3803701d217da01bc00114520104143823d07ae044c02a8073139e062c01b80a4809300040018bc1088e010402283d304722d9422a845b00920c040388b8d00ae0432024c7b50f861ebc2398341031e28744fb402b87a608e42a6823d07ae03a41038bc880071204001834f00022f040158b6508be1362015c00117820114015845508b611b439c8049068201360a388008093051c405402b82c22162013c23f0466061a002c5ff070d000e0008005000628a41ec823307a60f342a58027053206da013c001000a0ef42c84005846600041cf837f145208f41ec8481069e272c5d48a34800700041dd83b9073d0006000802700ce119c5b2800500d2000c1a789bd125a26da013c00500022d940b08bf480030004013883b02c20012013c005000220940138003008a00ac41e842d064a0a4c2e78605009205cc510804d107d01260008825000600ac41e8325000a009c022842d0526172c21c827f0aa2153c089812514620044212845b00b22004420814b03be204a002c003069e134400080450aa208fc2a782330226001421c8b65104a1ed44b8802b107a061c192804d107e0aec09b8048809b1324423402b80022d942678846800b0004002802b0f6901261a287de8057000441d802b02be204a015c001020220e2002c113000a00ac02487c1087e226c204404981fa0534144855107b20f4c1e6811310b6217421f85370c3a217a015c0050512000c1a784d10aa208fc2a7823902262194415817f087e1f4c44d8425064e201c22f8867033a063c3794005800a2f1c01580fd105100ae11c823d00560e34024820d01de040410440498056016c23389b70092057c40b404987a60f5c0fd85948057000c192848105120d3c26880450aa2153c08984d908be10942218149100a20341e683d705e603dc3f3838b0c3d001600282890aa2153c08987bf0f86117c21284430f8a009629b87c717d21ef2002c481095a000c1a784d8800700040018005004a00ac024883a80572d943da83070996013441f4025800a000c0008025005620ea02cc44708aa115c22d883f1086200423984e102221602015c00117b90096001800516ca01a458a81470056201a002c025000605840008059000a2fb43e1405997e220fa026c033095a011411f8239176a2bcc40087df034a064c378402580060134002802502c21eca015c3d307ae119c1c6806703f607f44e189b705d60eba012c003009a00ac21380450ba201440b087a916ae1f1401285370fda1f1a028c46916290136000815f0292058440988010f6a16fc4ed8be280570004015883d09a6211a015c11316ca00ac432843f1136201c0a38049800a1efa015c113004a226c21f89bd05de04b2012c14902c21ebc002c2ef1725000e000883716ca21340018001106e2d9442682890aa20f641e983cd0226110c30e8a8110aa14ec40a400390a614dc42a8be91095000600080f900062134002885302c2057c0a487b7102a200c2df8be4800b05840af87b713b62052001c0f900020a5421c800100a203e426880450aa208fc2a78239079a0f5c089884f000621442268473000a109422b845b10aa200c01287d1033a063c0a381450f6e205409b89db11f21f8442987eb07160d1c3ca4025822210b4140802b0b9627b42c0851511dd00160088a31000203e4427800310a211cc2268051085a13441408045047e08cc1e6854b07ae061c002881511f22d5c3f5838b10a60dc41d286b70c622342002c019047e08e40ae81450f6e200c09b81a114fd000e00080f90992215a000c051008a001400184c50992009419280010fca180419e880f0f92051407d8822804b132443a400380a201241928327000621940bf87d2800700140288049064e000c0bf84c70fb5000e0288049064a04b40af8149103620242df89db004a14dc4384001885a01341a18357038a177c2ee80030c0626ac4f685970002025420381a70911012602480f90a6a137a024c005098e03e4268843f000a01244078147101e05243df80450292051440c89db0bfe21a416687ef03e221aa024c54f0c0211d435183430fc9001602880f909a215442a5811300b20124437817f087e12ac3ea8173064e00141a187e3031a1f0c0c8886702be052440e880b13b616fc2d94191899e21ea0c6c2b10a9e0f4c1eb816102ba051c433881d1016274c22d8ad3076a1fe452c887907261a9a024c05900a2)) (q (ReplayFast.packedGroup 6 0x7e008801e850f084c5ae427d8a1a281c1c241fb8a6a218c07f80010ff6054441141a7847608c40f241a5834a069c46183251181069e194832b127106964ab88c7064e2502008c1a50cae00440d281a70cba192454b85f10c4e07ec11c41a5802219743248289051a03541fa83b50a2606942f886271746069e0d3865c84a7092408d423d84e2034c11082f48473145c52b41a5834a0ff2106ca9713be081a008c0110cb908262588a4e840f0924042420582a2055409e88fe83f70fac1f386ba834b0fac0d241f1916e050448441c5973e183a0dbc0010301069e0088666834b0fa4359419b87d615a20c7c18f033625bc29c892a833714dc29e8930831f24bc4ba853b12d905ce53383ee821f094c0be810880e7000411f8233030501c616e88a6803309dc0874011803201c4008866080e319240398677152a17cc2fd897d0b1a006433c824b151e155c584811b0cea19b4277866f01762ecc0b9825900e219ca039c649031e19bc0cd86790af601ca0cdc2870496046c2e1897d0335063e1f98289051a063a0cdca8f0aae2c2433a866d09de0ee454f407387e6298403940198af600620c9c3e903230d441ff418f81b62a2200cca91003203540698b8080470554011418d89ea09444da898c803b03b41154019803200741fb8279156a2dca0bfc8fb027a244a0b9c287051a0f741c5414d84e22a7209bc25d093e1582096c25d148504a65af85e706e9040608088a91141044610e84f50496155c4cf8625044e2ab2087c4bd034103e613380f88203226416e82e3122903e61228a4b16e103de4728147111103be4c38106813f0d44531409584ce224a039c1ab0cd501c62f6866880d3055409e890a80cf05444904053970a188a026c3f307b5005e1718b1a8023005c00882d1083210441448287009a03f40298939126a0b64238893e80a70b4420c84110512014c16982df08e22532029c2d108321044144894705aa11c44aa404d802e004402982d108321044144828700ce229c45682d50099019e168841908220a2403382d305be11c4458406785a210642088289050e229416c84711155014e00b801105a210642088289050e197402985f308020b8416d82e508e224da029c2870b4a25f4029888313fe01ec24083390c99015621885c480a70044168841908220a24143806900aa24cc16e804d88e224ea00bc0170cb900b648f83ee802f0d3c00b802d080217cc2d2888300f625f44ff8481163a029c1438a2b09de2d3c32a402d80220b441ad4017869e095c32e8401166e17ca008c65d009a192c0168011002e192c14385f30b4a25f444189ff00f612041ac83388023004402985f300ab16944be8883065627fa029c04d0c9600b61ff83e507ce0fa4144828d0129005e02684010022192c14385f300aa005a008c04d0cba004444185a50be61002008c07b00e60134325855308220a2c20f8287002200b435189e50a1201c4355402d809a1974039807b00220a1c325825707d20ffc2f9897d13fe28e42408339002f019c3524011809a19743258289051a03bc03f8083010201ec12b85f10be625f451589ff1472155c2788323090625f44ff8481145610ac2d28b1d009a01cc32e81050a8e004400b868114661a1c0d5869a802f0a241438933104e107420c841104fa107c1f483c5013e00b4307801712060444029845314b500b604f810f005a16b42bf82b706c10046208801102522ddc33e407380e6013432e864b05120a3444185a50be603be1ff83e507ce0fa404acb830d5901ce026865d00e6134c3258257050e01ec1ac864d0ca60fa41ff85f10be6189c2d2897d163a28ac51c80a709de19541c483b70cae02545318638812b25f42ab86410846107420c8411083e14745198acf0c7a2c3c566866680cf0ef40334073850e013432e864b00e60c0c20089450be625f4515853d01fe246a039c287128501c6279893c809b192c12b807100e60d3c0268b37012901ce034809480e301c407780690be60eec03940ef812a01c41a782870b4a25f444189ff00f6120419c8a27077a1a92026c6b50d520f7402640958be601c41dd865d00e701cc1fe408584ce09ea038c65d069e0a1c03883fd0be616944be806700d2220c51589ff00f6120419c84f30d4901c61a7828705120c2c1f2807100e70fa41f386ac80e303a453d406984ae16944be8b0b1105019e2d2897d15562c7202cc3f51705015e1f483fc80ab16944be8b1d06e228aa028c4ef014e2baa026c28b050e29cc19b8481009301ec57b404587aa2cba020c371052d005e08a8425002e0044516402b86c62c9c52440279172055444240258876156c504400582aa0012011c151124500160a889268007118c2f74001800a000c4258001067e00940118005000228a40ef881713960bec17c87bd02c62162011c001067e001401184450bfe0f341eb83870b2200961998331004d008e000833f047e08cc011859106660212011c001145208cc11e88c8800b00045148233047a03fc00282f7133100160118003000a2132011c0ff000228a4119823d05fa23a45eb40058006008c002885280472f4c000400581fe000c40a8001178228a419f8233047a13bc0f48381073e1644002885108ba14ec42a400588d212b44dc4003800228a4119823d0046000c00289a907022a1a002c0050002) (ReplayFast.packedGroup 6 0xaec577808c869b059413a854d07ee09dc25e84c10482267427582030a650046008876107d21d420bfc46b066500460088760819312c4064414d8b0e28e2008c17f002215ec3b286cf0e5e0ff413382490be217ec313858d142e295c13d80c70e3e144c108814d0e19004621386e30ec61b3c397875100221d1c0c885f3035616944be86f9110627fc4c5841880230d3439787630d9e104400844278ec60d3439786cf005a1d1c0d480118df212f41fe83f70be617ec2d2897d0b1a2c744418a2b13fe289c12980a700f613bc24087590e3e2aa45a782a100210d362be817f869a109c3b18a8b04ba127c09b84110df2059413a8361132205fc221803913fa139c15d81a0884f109c3b2841115f21be2214c3510962275a213cb8f0e5d109653483ee869b0d3437142858be616944be8284883301ec2408a330e1910460d5872e880f08641a0434d835a1cba167c5a30c360a1608789fe8507059456b428185462d3a13fc57b025908a623182ce844b09fc21286350cb604141428283085227ac1fe8547045208942f8869f0d5e0d041a684190d7109fe203827f084a196c20883e905011046212857b156a04dc34281a90cfd101e32d8411084a0a0631a865b020a0a14140828313d615ec0488a91108a117420382ce84ff191c27786350cb60a1413f842907fa17cc2f18373050604144f582250bf6163411484250502094c5b784270af60244548884513c6117416744298cb60fa432844278d2a141434644258cca196c1f58635050a0a0c2a4810513d5108e23784de872f0f7c145855e859f26dc167806104550d361f6828505020a0c4d885e9072e02fc11583950126144c55c834c842b11dc4d641b1836208544d0422d896a08b220ecab706c60fdc115841d075d10861fa80df0219107e115814900c201dc168809a85f312e417c441d876a0edc4b244198422086410e869716521a4a209c57b13c5027e1f4809e88230fa434c44098a5209da203c84507422182202c27913d1100e1f48348868b0d142ab43e586320a221c2c0b9003e0a8c1c243d988c607ba1e9c29f14e90e0e0728529141d04a627b812886e306d411088e280930a641b884ef15420e0c240804913c90f4618d80b882930fd4524406980d205221e6c47b08050f2e168810c874b1d2c1a8875486eb24ac45e814b121d0dc61ee8aeb1456029c3118b0d0c31045648681f511b503de07b8114864703dc19142f581ee0bd217dc0f705f5000e07b8002802303dc00842e581ee0b9216dc0f705b50dbe07b84e8847f03dc11f40dd81ee03720c5c0f703150b4e07b82d285a303dc16842bf81ee0afa164c0f705910af607b82bc857703dc15d40df81ee037a05cc0f701710ae607b82b8852f03dc14b429581ee0a52149c0f705250a2e07b828a851303dc144401f803e03de07b8644866f02ec1de833185be0f545a3432f82a6225a196c147111503de0d680f68653174c584403d867e00f41c442d9823a0b62155c2ab055a0cbc196837707b5008e011860e861708741a040db87e6036a183c33716410b7e1ee832884730ee4183404187d608e2017c02f0081005e16f801681b7036c5ba4001800228ba116c57b045909de13b830a822f08dc08b42d5892a2ac2164c54b13b908fe16a8a8a840b1534580403f973200fa0f3c43303cd05f60008aba823309742494117847e0b2208ac3f305f615d2089c57b0ac903de0be8637022e044c07b88c5030a25ec12e807b023204541b8869c822b046403d811504ca18cc10e8132822b18cc1b7868881ef05f408a80f682ff152c5bd4115835618ea07bc63701ee127c03d84810d3a2bdc33840f78c6e045c08981810c6e097434e82590d1e104c08a84210226142c27a817f01ee133c07d8205066105f60be864486e319c41b7c8830b5618942ab417d8c6e045408b811306c205f432f866304ce09d40ce864f095a0fc42b6862b16ee18ca0bec115022e05f21b0c25d14f10cf6055821d01dd046608c868e82fb09dc19e41198d2218cc08c83610d16098c0be41198232045408980ff01f62e1a08cc115023228f2192c271166105f6124811304f60d0c01b81330b8605f45bb832486c3087410c868a86af029c5ad42138426092c557898c868f13cc3084345934a2a521a1c5c704f50d0602a827a867b12f40ce43378a9a09e44c9433384f618542a1432986b22af20bfc115022605fa07bc32901ed0526470814911e10cc608a811311ee0524472432982a604f444a43278f4623b2192c67b09ea1a0a116c48b045a15dc1e383d1135a08c423f422d845a08dc4d683cb08fd0c8e15f857285f3149417c430b897a15e2183c50512fd0c163b485190e4102360d08b3f05a1004e009800b01190c060da822103d10bfe0b6849085fb10d44d742fb8a4a147c14440ef849203bc10342f987e615c217bc4f5043a1842094c0ab02510bd6037806d003d0bce03089c485d70ce4095860e84df24a44b481f312190046008826e85cb00445d642e380222b1216dc01115250b660088adc85ab004425440dd802203720c5c01103150b4e00884be85a3004457042cd802226fa164c01115c50afe0088ab2857b004452c42bb802212da06fc01101bd02e600880b8857300445384297802229da14ac01109310a4e0088a6e851b00444fc428b80221402144c0110849)))) (q (q (q (ReplayFast.packedGroup 6 0x293c36a83610e4901760678259080a09e407b898513fa01c4532805b0a3e037c02e840d08de2d8c15e405d8a3e15bc12c82fb05c605a40e9818108fe017403b82d881bf03ec0c4831303ce0b8a02dc0f704f20fd412c8ab7096a037a01fc057034a15f402d8513012a1d043af874d06aa0a4449c82a7088200fa02dc49f01aa015c22683b114820aa40f1810300b6287c4e384d883c7096405b81e314010aa61d889bd01f6077c5c341a580ae101407b8111130a0aa44fe81a508e61d0c39b86c90e8a0d4c02942c39166051c48240c98ade0322001c3dd06c6000a146c46304b214bc5b3841b037207b41c484c3023a21cc17384dc81c70ee41b1878701aa052423180cf04b2101407b851f130a0184501828d083e047c244828880070fd4071836301760ee406a87870bb628540018148852f0f041fe428b85b2060211fc07b07fa10041e0834f06e60a3c19c421588b20ec20e5cb8f151e1e02088c3f504f215ec2ba8091094a12d417d40e187c20b6a064c2d505f5015e11f80570e061b14395824f01921cb41b183b701c217c42f989b10b4a25f45d78109014e01ec5a48729062e0d444c5873307be0e1c1ef825d076e03541f9843f051503861f481910e52014414b873281930fa402cca6916bd015e11f8057076e016407083df04ba0b2202cc1110396032402b8363047e0b0c2f885f30bf626c42d2858d12f20a1c23a80a701262d2402c82b1065208543a5432987d20c5c1a8834885870fa41db8363032208543a584a107ba2d2457280b3010e01641618384842b09141db8051043a13d410983430e32099c1c1874c8223072c064823f00ae0edc08886d3042a17ec2c68287018e1b0c1c186d4842b0fa40c882970d9104461f485570222188c05385e11692064436441cb8d82032402b823f03961c440708713052e1c1c21480390dd50386070805683970fa41db80510e0e06442fd858d04a62e3c38083830e25032631486cb0e1208fc02b83b706c60fd406487550a9609741ef83db00b21e1c2318513042a15ec3ab844308ed032612284f504260d0c3c3871b04ce14a43ab405786620fa420181cb0652015c2f985fb0b4a16345af8495018e1d7c4f18245043a00e42bd86f701921d7a0e5c2450d9a129c10e83fd068217cc2fa82270b6a16240e581550a890ca61f4832913dd10d635f84290d91100e36082490e160cc41f4814d07fa1c442f885f30bf6097431385a50b1a2e74129807b086a1c02198c6cb0e9e1c245af85a50b8618a41988bb087e70d8c202809308060ac402c4361843204ca029c053144d0b2606a849f00720a2c2b34215842a0b22070c3df04fd01460708051169108fe11f87270e061b14395835307d20ffc2f985a512fa2d7c396855706c21cca11fc3f308120fd411f828709360d4c2228717160e2ec425e82650de1126e23b871b17621d5c1328b07097a1bd211fc41308120d3c2e185c50b4a25f42f08b9d12f22d7c03d80a7047e0d441a987370936128419c89d101aa0ee40a48a0f174e0c64001423f8e721d3c2ab835501aa0ee45078a970eaa1d0c11f875688271b1c1a986ca88131c141a9870887e710241f984b306c210042f985fb0b4a16345af84950826031c3af44b389660fa41ff85f30bf60ca42c68363050e11d425bc3b905b911d6202847b08ea1c92259c75500a6262a204c3f30e1210042f885f30bf6189c2d2858d173a094c03d87010812097421ac4130e2628fc21f86ea88131c441948b8f01b61c4a1f9c6c10d96091410e83f507d20d0445f826304ca1b5436184090d7d0f661f9840886c3127c1ef825d025a159c2bd83b901aa0a2c01cc25d04ea10d41b0843f007227a216ec0d507ea1e1c1ec83ac85af247444e82dd05ae248c4ea891688f30e8423c44b1855a25da257c2530e4500e601c89fc89530a7c187445384ca2ec2194c5a512fa114c19486d30eba2d7c38844a789ee1b0224dc6c70e762d7c38244998d8a2d7c38144958e5a1b34129871c80f301e4043801e857b0af4144811f1535124e25a8289023e079c5634491913a051c47e448f89aa2232245c3b108f32adc4b2822a841f11e45bc41a387d205320c2c601041d037e0c3818502ce047c08e828901be0a342108369034503de13c848f09360bec07b84c7156d122625a847e88ef031c3844475818e1c02239c75d0e961cfc1488355127111563a283510e9d114e396873309f21c0a227c3e90ead11361e48a3688971cd43b58a8f0ebd10e61f587290e5610e4377444983ca2c7c0f541d38476074a107c1b5041d111e2538495051101e603c801e888b1c9c38280c70e81110e2d48ba2885b10b41ba443d95ce2cd41b483b4879706d429582e280e30abc2c88437087a2b0200bc93b002e01c4499431d84ea0f2a145c54b07ea0d8c507814909f60f6c231852f051611ec18e8be081c7038c16a4079851a01e2143c245050d10fe24f899083ef086c0fb443986a218b451f432f865e239a1e8c2bb09b50cc611389a0800300040cf42df95ca0b7c198891907a110d64c7836104ba12744c8803900e628ea004c59f001110ce10184eb168510c61278108884f0a8c1c444198832109a216c1631699089608f828880130894004442b844a15fa213c2250b791066112858488230a7c1c4407384ea128412c816514fa28cc56580730112) (ReplayFast.packedGroup 6 0x50e1aa83510f39020612d82930ac501fe44189ff010201fc24184850831050612d85030ac104fe54789a5032504c614f8042822b1d0c24386de82231ca41a8872a81ef04940214003972a000c3c240e38f1e042206fc48f0031036612b814c800f001c48081471145001e0ae8006819305840a3890e810f12d4144401b80360ec2026c54d009901e61608457076101b61e383b280370da4297400f8036003c00a8420803312440ae801880bb183c02e889d028223f202ec1571771015e1ba842d1146053c48040538c1e014c0ac813f120d014e491814311f900fe490813f120900660a2888e800f051444b400384a2093c3be400180ae000400180070e52006402b80010bd61ccc362825704b21cac01f83e903221cd42f885f30c4e16944be8a3f110615644cb86ee807f0fd4000801914c200fa000c019000e1b143968001151612843998a2709e6188431185e50b16178411f88828003001c394872d0d8a006402b872b06a2014c399849f094a04dc08884fd0e6a10e415d80008033017402b8073000e14d402e805700321cd453689810e2900660b2806d003101c61fa80d5063901b607b8ae880bb015c02e8b550afa015c071805d800e0174377806b8e6a1cac136820880bb001c2bd86c50e5a1ccc39582570345004e1ef82388003059412c8a3303062ba426b8013023a000202dc737009f0d4439c403984c609943764007800e015c0b2825901aa033c1fa831d023a2d0401c400780d6001c1dd804f0a26025436a86ff0e82092410f826502fd013e02b800701fe00e425080f501fa0eec035800301aa0fd412c804f1516016c1da83c907aa11241cf8aff066a01ec1a784010be616944be8b9d03961b4a02dc3bb137a016c20b860b1119016e0f4823513d201844e3818e809f015c06a800701fe2a641dd81fb01ea00e4250806b00060fd42be83e1131e13f4281804f076a0f5402d8a1306da268c1a7807b080217c42f985fb0c4e16942c68b9d00ba1b2c51f86be80b701e40eb809b073e021a027c3bb09420e7403882c50636026c03c4007807201ac02b8003000e013c545851304b207ec04a806d0daa1d7c3b589af1336295408f8221154e029c0d3404f800e144c0358057007214d42be898f09fa140c0278791012a1b543ab872504920fa4203404f84e20f2a003c03900d6015c00180d5071e1e1c226894907620da402d89bd019224344b488db009e11440fa80070b4216c40d58130819303242be405b81aa11344a484a106b2036419d805b00f103264c78503094201c41628079130a026c1568087810e268a03cc0cf04b227a403c8237130501c6250828913860b5400584cd096101b604a89670ebe13cc3b5406b80ae00e400180d507ea09642028371027603dc08880c900d60eec07e80ff01ea11e421e823b037201b417d811f1696184a036c259156e12e4112818280d7032407b806b00da01c417d40c982d22c12038c35904b2047c14d846f14062afc189406d80d6149428f80f704b201b404884b505f6047c5018abf092501b616e83d5079201ac07b82590192047c5018abf023e01b426a8ac680db0cd421b8ac680d703dc06a848b089a252406c83590676016e043809a8073035402b80cf07ea00e41b180bb077228441d6846300b609d418e89e9001a002c0f782f505ca040c1c48b2503a217f202dc0d507ea00e41dc8363075a284402b80bb04b200fc5aa857d00d6016c14682210649016e06a83f514220ee41b183ad08c60b744b9847b13d2040c5b3823503ba07b201fc0e300ad00e606a8057019e0fd412c803f02ca29f413a831d007227a456580b715d20aec28480f7133a2bb4180838d165603fc1d8403f807e0eec1ad803f01fe03f41dd805b0a260e8404a806d0e8205ec10f82d680db016c06f805680b700fc1dd805701fe035402d8a99173610042fd858d00ba01b410f820c80db10d4365405b80ae033c2028ab7130a27f425c805a807f015c01f834f00da01c40c085131776045406fc54d01ee037a0c0c0d507620bbc176806b1176258c0a7890c80e3015c036803f069e035429a84d3099a01c428980df1776045636a86ff0eae092413283e9043e0d0206fc259080a09e428f8525130a2ba4500823b023e0b8a038cab7089a25241d8857d14820b04552829280db0d6c01f405d8daa094c392403f81aa015c01f805d00da01c406f821f1251037e2898259042203cc07d822103021e445b3852f026e06e40f68591062611a44ad83a504960cca038c44d076204b403580710416256c1d2826f171e1c92038c21104421e444ad83a5049625a41a0811507d61c92036c05704b21534202811101222a444c2807107c612d410782fb074e11bc184405d807e035402b81a512b605ec1338a6d112601742898a0c80bb1c5c1aa8718807f035402b8535007e01742be849f01be144c0c3806d031202540e9c74d06a21d5a036c0d509fa140c0e9806f00da0abc4f08a65064a14ba0ebc25903ca280c11a89e883a713f412c81030302075c297829304e22bd20c4c0d507ea096452083c9075a01ac16083250a5e06e40f480f10585061e2898259042203cc07d82210f2206042978b67037207b42c8809506261b5423482490665060623184570621037e24f8259089a25241d88a4105820a4c0b48aa708fe1e44256818700f6)) (q (ReplayFast.packedGroup 6 0x13f40a782bb05fe03840358531002209d4010800501d603ec0ef80271166256446b860f015a056c1c9810d12aa251c174806c804f0d6426a81ed02a6009a002c03b01d203c42e681d5000a256446b860f072600fc1d48946800b0d6426a81ed000900ee06f84d5113d008624e825b166613f40a782bb05fe038404a806b002603fc07e83bf06b2037a009c03b0026084407f80fb0042074c088826707d6051c1a082470345008610881510386033c038802104ea27a404c8097016203541c78066815b096c2a5827503a2077c12081950389019e46688d711661004023809d0be617ec06285a50b1a16742cd80ad03c6081c5d040138076054413a89e90132025c05880cf00e20354009810305ea00cc0338143009e06b436e406780ce183a009c03b07762e6c01d83bb019e01c407e808f002627645cb812102a200640ae889d02c2248a0f1c1e30e5105760af815d11690066238845b00310546067827513d2026404b80b101aa0fd412d835b077601e417a810302a2085422689b3164508562b184d30acd054612d854b04ea07440ef8241032a01a201dc27513d2035412d854b00d62ccc0a7849d09fa0aec17f8289007603fc0e881df048206540a884d908ae08520a8c4d500d100ee12d8b3304ea27a41fa80d50132025c05883e1093a053c27e82bb05fe0a2401d84d908ae116c22c819d076a08ec1ea895f0675037e26c845b01bd00ee0a7825b166613f415d806b04ea135401d8b2b033a08ec5a9888c8077096c59984fd029e0aec17f828904ea27a404c80970162035401d81030762173411d89c0807701ac26a8359069e096c59984ef093a033c038827513d2004c06a83f50a9603f420085f30b4a22341c68195076a09040ea827300f600ec1428101115e05440af8886850b1b1c5ce872684e70d7420085f30bc617c43138aff051e0dcc3af8a170e3907ce2988961121224940f985170e49064e3cc81930f1509c619f8b8882ab05540b088f512d622ea12bc4650761053e205840d029d02f61ee82a3017a095c1c58365052909be19f838103d5072e1f581ca816b02d41684257854602f459e8b4e831325bc4a8839311b903260648b18829724340a588ba82a7054c1934137826e22ea06ec35903120a5406e83d0849717cc2fd897d0b1a155439984af0da5086e5db873e843323641c9894a800b001419341e984ea118414981e883f706644698ad083e307c430741f78f761ee44f5407980f2272400dc01b0759019603280d8837b0d8c5a841a394da1db20c2c6e9084a1b520acc6d30d9a064c35e41418e9605343a2413b80021b14399802d0db504be0c2879a821f02dc081406b84b6159201cc06b00721bba035c06b00721c0a06cc22911d62ada035c03900d60504008810f02b204ec06c80bb023e096436287150e66146c10d8a5d09de2a5410d812f0be217d42dc858903ee150c0d781e902c203fc07d889081b3047c0a080110d8a0f9c39980d90e5905660da822101a608f451e8b110455043e01c806b0282043c0d1815881030d3c0408110834715ec2f54159807201ac0a080110d8a0f9c36d8733050a0ff20a4c2a10555043e00883e7021e096c2bd856502221ca41fd89a703c50506202809301aa033c00083f70a9a05044c2810f0772052420f82b1139a0444395858f062e1ca2087c10f0f1e1cb439583e9029a1cca087c77d0ef21dbc0d1877a81bb0d64211406b807201aa05ac10b0169025612d80dc810308e45488ab70972131c10c84ff037901461f583e90efd00e60d586eb0356014404a811f0d7e025436b825b02260204379803903f61bb204ac6ff012a095400840958d7e1bfc1f5815901aa02540a38a6d0a26084454c86ec81bb1414599405183561bf45c786ff00a2000400886bf152a17cc2fd80dd0b1a094c376405183561bf45c786ff04961b5c37a83e90d7e00b40a686f30dee01440088a950be616944be810e80a310141b18051096d043e0878b7c84ab145c04a425187d6113a11fc517112508e62938521052a086211bc117033904ce2a382cf006e2dac099423587ba0e12112c43b09ad086619c89d105420f92106c25f048106ee2988b670772118c0a440b3837602cc526420b8af608b4548809108ba0e5a104c2a30555053e25180e0828315ec17c814e810308b42bd80810a22149c0a041cd849e0732058c0b1016e007a0fdc219148907d61af812883db0b1c179845f137a067a0f3c4f5043a05a208ec263028d02062bd822d0102102c08e41418a420afc15c8140823b12e419140dd836a037412c811c830b1e341f7877680ff0adc15a807e82cf1b341f786e0826f054c47a411f8af604dc1168a9101221174149411d92fa169456c40dd8a9a0964553816704e606d457a811f023a0afc06e8ab7030a08aa043cab713f612e404341b784b205940db85fc83cb08ec11881e883c71b6c1f786c483bb10cc0ce41d786a21dd20e5c3e707d21e920dcc247048a1b620c4c4bb031106961f5862d0ad1013e1aa804e83470fa40c9c2550299064628380bd1689062623684dc830f1b2c1f786de83072a1435f418187be0f4a0bfc25d087d05ee0008010805f10bc017416984920d0a046c2750119056613282670dfd053e2bd822d04b6020414983c90ac2125c15c82fb09d9051e12483408287050c3cf83530f35) (ReplayFast.packedGroup 6 0x7ac023850706fe0de405a82bf0632023c5cb404780220f9c1df879705fa0ff402b84d88037001c002801d005606d407f80d3140a066404880190a5200441f3800d0486149c04c80970162006c5a584cf057e11c455483bd07fa008602385f28037001407f802b001a07840da833f000e00740698a050332090c04c80190a520364293805b077a02d405e835b004213642f9848112fa156400d873e80b700ac19f8005003a001c07f80190a5200441f3800d0486026406c83bf07fa0c3402bc5f306b2011e2d281e307ce05040c381ad02ce04fc373402b800a007404c8097016203fc015803f834e2b5a01dc4c10a6500ae0028019003a026404b80b107ee09d407f802b007e2c4c1d1803a807f001400e81fb01fe223201dc1e515ad00ae002801d03f6006413a80270a3e149409082d3046d00861fe840107d2013c3a1401b8202005c10f811080330fdc13b400d836a0812003cab5000b001c002800d036a08845a98233046203c40698a05026a08f42be801903d600cc4b580271445006607880fd036a08840698a05026a08f413a84e3144a0f34013801303de066401a802b0a1e0bf4112400d800e06d411080d3140a04d411e80050afa003400581030a5a02dc2078127125222ec0ab88f4801b00142be8007036a08840698a05026a08f428980f5001a0c041218019039614b4207801b11be0ef418183fd0be217cc313897d004215f426d84ad0336112a010c4810ab21dac5d187328037001c11080050afa00340da80f503d6034c5028135047a0cfc00c852d081e049c00d80bd077a0d6c54184de80370ea429681cb0a260efc1fe830d0be60d3c1ac897d150615f426b84ad034a112a00cc22103d606d40698a05026a08f413a89e90776009c2918199024211c42468288801b06d411080d3140a04d411e84e3144a0f341dd83b90332182c11289ae801703540878026800f00142be8007003203fc07580fb01e6003400d803b15fa0e24005831d079e0f1c1c3400b80160a7c1ad89c512b627d402d401b804e00142be827513d204dc04c83f504ea05f4090816d032e12ac26d84d700f20d6a006c01901e603ec075800704ea07440ef81db08c200340138066801b0014047800d00860c7c220806707ea13940dd8a108033001c002801b00320084013803b017617e2010c0b703d600cc08180d500cd006600d80050afa001c07e80f503d600841ad8019008e048401340218776019a00cc35b1736249445b801902c6257200dc0070036009c002857d008e001c00d80270022072c010401b807e00142be800704ea02dc00d80110396011c010c34f00420ffa00dc57d07ea03544f4801305ba0d8c20b801a807f00142be800704ea03b407a803f008e0fd44f483b9082e006c0134047802214c4035808a807f0d3c1ad840107760084008402f84361b1a013c0cf00e1001e0138005000e00bc01d8afd0176011a01dc531002215f401d896712d213cc28b876a805f001c017834f004e001407680ff01fa03d40f5833f007e2bf41ee861707162cf41e7831c807f14c4008857d077e063c1788a31001602b2017c027000a15f40178afd01760254008803f008f172450a8389079e0cfc18e80eb160500fe04a853101762a8c1ee8afd01da03fc07e826f07160f3c18e800b01bd00be01380050afa001c0088531039600bc4b485170a36064c3b5402f8a6203fc1df808b0606063a003c005004e15f41908275071e03544f480cf00e2026405b8007007e03ec46788db1176259c04e8047018a16744d5802f12860cfc09b403f816e040c0098b8d03d5001e2be80ff01fa001c09c845b08ca063a013c0050afa015c1a7802715fa02ec2838095039601b4046803f0afa0382046c299168e2d841e7891914d603a4037831c80db0d3c27783bd06fe104c1fe85f3049616942408b5901c5009e02b834f09de00142be899b082e01b400881cb00760ff401385f304960a3c2d284810672056403d80e280db0d3c13a83f501aa27a40678071016e006c07f81d103b611341d883af129207bc1eb8369053a0b3421d833480af00142be806d000a015c27f85070afa023406e80e1925205540a289630c0e2432046c05709fe141c0028afd0176025415d83bd01da03f4070800b024e069c04640e18a6200442be80df938a02b6003813908b606240af81611145025657e83b9037a01c202bc0050afa266c20b8057002201b40458359077e0b1c4948969129e0e4c46d80d101d204e40a5408b83e625844ad838d01da086202bc005082e266c2be827507ea03544f480cf012e026456880710162006c07f80fb03be0ec40f7835903e1006e568801303de006c07e860b00ad01b607f803f81f6077c09b4013877601bc08140058a96096c00281b501a6088406b8aa7140a05ac09a80b103d100160098011000a00fc035c1d304aa0442033c01100830f9c01083fc807f00140098011080200862f985a50be2189c1f381e3008206143a640058026004412d827516660f840a78095093a13bc27e82bb05fe0384002834f00762a541af80270be60a3c2d28339066a01ec48c83150636022c018803f01fe008201fc28f069e00441f381f714d60b84142402181da0efc236802080771c74536875e804f2a541af8a18804301b44798339021a119c56a8612800b004c24e825b1666))) (q (q (ReplayFast.packedGroup 6 0xf4028801b00b608ac00a898514160ffc2f985a50092016408385270a4208e4053829500c604ac15082bf160a12d40b780910136135402f806880c72bfc2ed405b8a260f9c00483f70a9a008c05f80d10196009c1ae83ff0be217a41cc401b80a2002401e8005009e097c00883e704f20fdc2a68023003a0ef400a8985141603d402c85270a4208e414a801b02922d3a00dc3f90bea162428984ef0035016620a81c102e10146004803d000a013c12f801107ce008c1ee827907ee153457c804900a201541158097013202e41ff85f30b4a038c03d805704fa281c0128afe80af0f741c3838906ce0a8c18e405581a603440518ac9048228240b580b9084e062a028c0050012013c01e84bd04be09e42a680ff00a2081411d81dc80a3002400883e707f217cc2d28005009e0fdc01e80490046007404b8099017217c42f4805101c601ec07f83bd01fa2be412f854d1592282402a861702560a8c18e8af1047610cc02e405589a608245a740518a260f7405f80d303160e6456482a306ba28241c5403d809e002400883e700460f741fb854d000a2a4455b8051097212d426384cd009200f408282c710920fe44a389590be60e442c1831507b62cbc1b282a1051101460048ab7095a2a440118005003a0fe404980190be2261426384cd1362282c4e882eb062a05e41a586de809f0024011849d041501063958709050e1c6a01fc705050e1c5a013c3dd07b60c6c11a4009809e008c0048011004e001400183f501aa2844289803f00820e940888267174618ac313897d0ab204541a886dd0e0e1b2408281c9038e04ca020c04f00460024008802707ea03545088513007e2eec09d8728804f008c1ef800900220ee41b183f501aa0eb450884630a26013c01f83eb000a01444f3847b0082098413a8b67022215ac1c381b9004e0d5c315405187ea035450883b906c60eb41ef854b074e118c16e806100ee0c7c05c841b030214bc059801e809f008c004801107ea03545088513007e00c44f38261112500c601883b906c60fd406a83ad07ba0b74030809b05320d6456d404181aa279c13083aa80630ee41b183f501aa0eb413a89e905ba018404b8030807f1ba436a804103a6094401f40418046002400883b906c60fd406a83ad1422118c39a80050e260874020847b0a460b7414a803c8083094436a8735023a1c92004c0090081012e1f3818d0e9500fe0b9874c8013002437486db000a03e436c4009809e002401f8345007e008c07c87330e5612741a9803d0e4d00fe01180050d8210241de803d093a00fa004c04f07ce008c00283ff0be217cc2fd86270bd216942c6826b00a201540828ba5175600a4054807d00ae190c28b818d0e561ccc24e803d0e4e0acc1cd83950786163c02580090185015e126854904ce05d40424055800a00ca028c1ad0e05013e0d6873480930f9c360818d0da5011e38d83530e2d00fe1a787110092102201ec3bd05bd00ce36a86c101f21b12018c0b9168d00be00286d90e121c1c04f8710804700bc3968023005e1b840d486f6804700bc396802f004600c4002870b156a0f643ae85d304261c72018c02f00460044002870b068a2ad43ae402f806600c401a802e806300cc0188039006b2d7c2d285f3006900c60198031004500d614b8128806309240188b5f0b4e16942db85c3043a09ec11381cc8063001438483e9006100ce362802700461b2c1f48ab502b100c60a6802b956a1c42011c02b004600143af870b0e5a0944133821d028d00ae3668023804600ac39a83eb00b200be00287028057008c015833d000a06b436c402b800a00ac2d285f304a20ff2015cb5f0e25009e35e81a90d7d008e36280050d82014436a8055018d00860eb8772800b070c0028038801b0acc194400b8ee2094c3c44007871a095c09c4005800a001c57d8ab5000a001c55f80fb012e02c40058371004e00cc01f400b800a001c55f80970162006407d800b159225ac0f581a709c600ea005c005000e2afc04b80b10032144c07e827501f615340da80d3140a00342908527032a0664121800b15fa02d417a8031006a00cc0c88389057e11c42778b0506b6008c040804f0d920e9410f8a5c801700441f3851300162ed40f584ef0a1e0bf421d84d907fa0d3c2fa8589003700bc235853e801706d41f3806f05ea282c052801b03d6143c17e843b0882002a00dc3e712e22b7c19f800b95fe13641a7802107fd001e0028ab5000a002c566800b000a0064003801b04ea025c04c8ad3016200ac57e82d1007a011c04a8363011e04c416e404787ee2b245638b1311be0e8c208403d83be00f2015c099012e02c400580050032001c00d854d0056009c28f852500ae016c17e804680b700142a6800b0056009c00c851f0a4a015c5698007158d015e13a81d9039e0484166402b800a2be404c809701620064003801b159226bc01588df09aa29ac1388ad68057001400c800700362b244d78099012e02c4015804797122b5a015c0050032001c00582290422144c19f836b061e1c9c39f83470e75002e0028007005608ac073800b0032006c56482751376018c0f284e305a6067a015c097013202c45c5401b836a034c11080d704562e2c04b80b0800f001400e8099012e02c41fb80ff0a9a001c00c802b0a5206d40698a05001a066412180910036) (ReplayFast.packedGroup 6 0x7e0008748803b00043ad401b80021b9200bc0010da100560008752802700043b4400f80021cf2005c003000206b4372400980021d9a002c0010e1d000e3988001801e000c002825902ca005c1f38275159629f403982bb133a068402f8ae9012e120424f800b0002002403d8af7173a0e94533400982ca096414581b6800300240058267001e09d4001800502ca01cc12c8acb14fa0aec0d08ae9093e120400080130da61b0c10b8a5e80170024001800f000a01cc0b282750002004c00b83e702220ffc2f8862704d61c52004c003001e0014039816504ea09645658a7d05760684574849f0902005c1f3800b03a60ffc2f9897d002a2df4004401384b22a9c0698221047a2fac58b40038026005c00182550e05004e001800b0e250026005876a8007004c001801701f20022009c003002e002c1a2876a8007003c00180170026005c005803280272a542f985a5086201ec0bf400f802e004c01c80f9001e1bba009c00f00161bfa007c00f04da004c001400f8072070c001801504ca003c0bd401580161cd2009c23f02f5003e00586d50e6a003c389400b8016004c002825900020d3401c40138026002c01c83f704ee12f455a8279000600040b2899d14a60d345288093045e090c00a801b0942000c0bd8039152a17cc4be8b0909de007c2e9401b800605ec54a85fb0b1a046c380800301a607f40bd8a950be625f458484f116fa16942f889b10a8e0f9c31f87090d821c1c0828b7702120ca418b821f14520cac03f83c50142235200ac00b005600e2009c7030017002c00983df0039004e00b80150036002c55a80030af609145458455002600d40104015802e006c00584010bf616345d88265156a005200dc00b0036000c12e81130221006e0e184010be6169400d401d84fe000a00dc4990e59002e001800100220d14001801b00020064114851300221ccc10e8245152a002c2fa82630b12291c2a18469003a0e941fb872300961d743aa80d316d2001c18b831d0126025c2c782b30e7e0bd41de84a8803b006c0b28733043a00040088a950982006428985f50b1215042778a470be61694122800b04c6007200fc09715e202e41688089050100761fb86d30e461d745d7810901a6001c29080a700f60c742238280803700040088733048a004c37e401782f6000a00ac6f703ea1afa009c2650015003e127800a801b0fb41cd400b87ce0c2a004c3450e65001e06680b28007000c006800904f20fdc2a68023000a001c20280d501b60d8c1d6800f130a1074030841f0382026c026807507be0832003c00300720054008800b000e0054008800b000600e41f383ff0bf616342f985a5000a012402581e308a6060c071400b801a005400483f70a9a008c1ef822d0af6082c0488a91060e157424b84b906de083c5d380e70455000e00680090046005c04b80990172000c06a80db06c60b740058013003e0074578400b800a088a001c0150006002400b8023012e006c00680050022002c2048007868a0e92001c00907ee005c04c8023000a003400180d501b60d8c1d682dd004a03ec16582ef000e048c02940258006003400b80230012036c04c8097017200141118b8a8007002400b8023012e001400680030017002c03782f503162bc4059801d84762b5a005c09901b2025c05c8b8b001629ac14f818b003e02cc111400b95f20fdc13b84d50952062c00f8af1016606fc11d803a8007002425e83f704ee005c04c8023012e02e400a801b000a097c0068279000603ec0058ac9040a08ec0ff819c801728241be8388800700541ad800900220fdc13b80170132008c04b80b90036001412f808f001a09e42a68b8b0216000c05985270a4207e416882cd054a0e24596804280070f9c1ff85fb0b1a08440028003011e105456484ab14120e24095860f02f21b6c5ae800b031a1e0a00bc0150036001412f800d001209e41fb854d00461014115801101a6039c03282770a2608045648a0902d60e240c5829f002e0d6c1f3800507fe17ec2c6801d0e7e0634382401d928e0acc020401b956a0022006cb7f0036002401180190a260ef400a8005001a005e088840905ee0e92006c0150036001412f8009003a025c01180fd077a0fdc07f801907720d6c2a6800d02560dec1bb83db063e105423e820300b9003600a801b0012008c1dc801107ce0fe407685f312fa023c00e8099012e02e400c822901fa0ef457c84bd06b6024c002801709b2003405980f705a100361f383f90bf616342f985a5000a003401f812e801b0f9c1fc85fb0b1a17c44d88005005e0104006804a802f00140018481099e156400b873e8037002400e801507ee153401183df045a15ec10580911522125c22e820f06dd00560118009002a00c42024015801209e42a68023000a013c12f801b069e00f40128027002a08aa013c00500460024022827907ee153406980d101962b0c013836501d603a42998b131119011613c854d003a005600a898500b2282c11c4025800a008c004804f003600f41a7825f07ba09e41fb854d15f2011c02a822b012e026405c8057140e0094022827c808f00240028023009e006c01e834f00220f9c1de840908260ff42f985fb0b4a1634071807b0472011c020828706a61c9a01ec00900322dfa00dc005009e097c001800900220f9c13c854d0046)) (q (ReplayFast.packedGroup 4 0x60028001002e000c12480270026006401585130a2e00440728a990062001600080170006092401380250046098c00f82530b82170c2d280090a8e079c1348169006e220c58e8005003a13bc240807b014e0794006801b00660cdc5828b4f001e0054150800a801b005c001802304a6170c2d28009110601ec1318027006e12040f3800514660082005c0290bd204140bb807d0b7606bc0d98087015e144c17d8599002210ac060800c8003005c0018249004e002c000800b000606b401782830035002e00b8221000a00b401889e3152203ec00881fd001607d400e83df023200e2018c0d3006100b611080d3005a00c60098019000a005c0018249004e00c407c8035005500b62bd800b96d2001c01740098012000c013800b0af6005c12480008017002c00f8017025a0f7c00e8023023e06c4002401f8006005c12480270003000c0098001005600661f88014800f005c00480030a9a009c00c85130a4e148401d801d000e0b4417b8005130208840c8801b057e045c0168b05003d00ee2798a5c80730324092832f027a0cb201ac0110a262db2019c01f0106005a018c003003a00c400b80ab000900c6013801301de005a017c003004306ac010402b84ce18ba013c21f000500060008304804b000432c402380021c82010c0010df5) (ReplayFast.packedGroup 0 0x5005e00045b48ab5000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17144 : (runProg 6 (evenMask 217) (s17144,get4 s17144 0) p17144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h60 h64 h76 h79 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s17144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6416,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1402,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3774⟩,⟨⟨Z265,(R Z6712 u64 64),Z265,Z265⟩,(R u49 (R u1 Z1675 1) 49),Z2734,(R Z4340 u103 103)⟩,⟨⟨(R u76 Z611 76),(R Z7587 u64 64),(R u76 Z611 76),(R u76 Z611 76)⟩,Z1860,Z2989,(R (R Z4826 u8 8) u72 72)⟩,⟨(R Z1142 u88 88),Z2177,Z3318,(R Z5177 u78 78)⟩⟩,⟨⟨⟨Z35,Z6528,Z35,Z35⟩,(R u76 Z1442 76),(R u113 Z2519 113),Z3876⟩,⟨⟨(R u1 Z421 1),Z6833,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1755,(R u120 Z2776 120),(R Z4560 u103 103)⟩,⟨⟨Z929,(R Z7705 u44 44),Z929,Z929⟩,Z1924,Z3038,(R (R (R Z4844 u8 8) u72 72) u112 112)⟩,⟨(R Z1198 u88 88),Z2223,Z3428,(R Z5753 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6592,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 (R Z1499 u77 77) 93),(R u113 Z2556 113),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z532,(R Z6994 u44 44),Z532,Z532⟩,Z1799,Z2831,(R (R (R Z4755 u8 8) u72 72) u78 78)⟩,⟨⟨(R u20 Z992 20),(R Z7749 u44 44),(R u20 Z992 20),(R u20 Z992 20)⟩,Z1983,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z4867 u8 8) u72 72)⟩,⟨Z1304,(R u45 Z2302 45),Z3614,Z6012⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6651 u44 44) u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1553,(R u113 Z2614 113),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u79 Z555 79),(R Z7494 u44 44),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1831,(R u49 Z2895 49),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z7817 u64 64),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,Z2107,Z3206,(R (R (R Z4889 u8 8) u72 72) u112 112)⟩,⟨Z1351,(R u109 Z2363 109),Z3697,Z6140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6432,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1409,(R u49 Z2505 49),Z3821⟩,⟨⟨Z292,Z6803,Z292,Z292⟩,(R u113 (R u65 Z1701 65) 113),(R Z2757 u56 56),Z4414⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z7611 u64 64),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1865,(R Z2993 u124 124),(R (R (R Z4830 u8 8) u72 72) u103 103)⟩,⟨Z1146,Z2186,Z3333,Z5452⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6544 u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 Z1476 29),(R u49 Z2525 49),Z3881⟩,⟨⟨Z465,(R Z6841 u44 44),Z465,Z465⟩,Z1760,Z2780,(R Z4604 u112 112)⟩,⟨⟨(R Z933 u84 84),(R (R Z7717 u44 44) u64 64),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1940,Z3044,(R (R (R Z4850 u8 8) u72 72) u96 96)⟩,⟨(R u24 Z1203 24),Z2232,Z3456,Z5956⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6603 u44 44),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1503 29),(R u49 Z2578 49),(R (R (R Z4008 u8 8) u72 72) u96 96)⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z7029,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,(R Z1813 u103 103),(R u120 Z2871 120),(R (R (R Z4759 u8 8) u72 72) u78 78)⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z7770,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,Z1999,(R u45 (R u29 Z3121 29) 45),(R (R (R Z4871 u8 8) u72 72) u112 112)⟩,⟨Z1323,(R u109 Z2314 109),Z3620,(R Z6028 u64 64)⟩⟩,⟨⟨⟨Z141,Z6664,Z141,Z141⟩,(R u29 Z1564 29),Z2628,(R Z4132 u78 78)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z7514,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1847,(R u113 Z2933 113),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7832 u44 44) u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2121 109),(R Z3232 u64 64),(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨Z1356,(R u45 Z2384 45),Z3716,Z6192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6496,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1413,(R u113 Z2509 113),Z3860⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z6811 u44 44),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,Z1723,Z2768,Z4462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7625,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1869,(R Z2998 u124 124),(R (R Z4836 u8 8) u72 72)⟩,⟨(R u24 Z1158 24),Z2203,Z3351,Z5531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6560,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1486 93),(R u49 Z2531 49),Z3946⟩,⟨⟨(R u76 Z488 76),Z6850,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1765,Z2807,(R Z4644 u103 103)⟩,⟨⟨Z962,(R Z7732 u64 64),Z962,Z962⟩,Z1962,(R Z3048 u124 124),(R (R (R (R Z4854 u8 8) u72 72) u96 96) u112 112)⟩,⟨(R u29 Z1255 29),Z2239,Z3505,Z5988⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6616,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1507 29),(R u49 Z2590 49),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z7285,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1818,(R u120 Z2878 120),(R (R (R (R Z4763 u8 8) u72 72) u78 78) u112 112)⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z7786 u64 64),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,Z2032,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4877 u8 8) u72 72) u103 103)⟩,⟨Z1337,(R u109 Z2319 109),Z3639,Z6072⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z6680,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u93 (R u79 Z1591 79) 93),(R (R Z2678 u84 84) u124 124),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z7546 u44 44),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1852,(R u60 Z2947 60),(R (R Z4816 u8 8) u72 72)⟩,⟨⟨Z1091,Z7844,Z1091,Z1091⟩,Z2156,Z3258,(R Z5100 u78 78)⟩,⟨Z1360,(R u45 Z2396 45),Z3758,Z6216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6512,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u60 Z1420 60),(R u113 Z2513 113),Z3868⟩,⟨⟨(R u79 Z343 79),Z6829,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1749,(R u120 Z2772 120),(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7691,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1905 109),(R u60 Z3006 60),(R (R Z4840 u8 8) u72 72)⟩,⟨Z1193,(R Z2212 u44 44),Z3412,Z5692⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6576 u44 44),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u93 Z1492 93),(R u113 Z2552 113),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u76 Z500 76),(R Z6863 u44 44),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1786,(R u120 Z2818 120),Z4687⟩,⟨⟨(R Z986 u84 84),(R Z7741 u44 44),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1973,(R u60 Z3056 60),(R (R (R Z4860 u8 8) u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R u76 Z2272 76),Z3572,(R Z6001 u44 44)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6632 u44 44),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1531 93),(R u113 Z2604 113),(R (R (R Z4029 u8 8) u72 72) u112 112)⟩,⟨⟨(R u76 Z547 76),(R Z7376 u64 64),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1824,(R u120 (R Z2889 u88 88) 120),(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u20 Z1004 20),(R Z7801 u44 44),(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u120 Z2068 120),(R (R Z3182 u46 46) u64 64),(R (R Z4883 u8 8) u72 72)⟩,⟨Z1344,(R u109 Z2325 109),Z3649,Z6096⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6696,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 (R u79 Z1595 79) 93),(R u113 Z2719 113),(R Z4184 u78 78)⟩,⟨⟨(R u76 Z607 76),Z7559,(R u76 Z607 76),(R u76 Z607 76)⟩,Z1856,Z2965,(R (R Z4820 u8 8) u72 72)⟩,⟨(R u24 Z1107 24),Z2165,Z3263,(R (R (R Z5140 u78 78) u96 96) u103 103)⟩,⟨Z1390,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3763,Z6280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6420,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1404,(R u49 Z2490 49),Z3811⟩,⟨⟨Z267,Z6798,Z267,Z267⟩,(R u49 (R u1 Z1678 1) 49),Z2742,Z4362⟩,⟨⟨(R u76 Z615 76),Z7589,(R u76 Z615 76),(R u76 Z615 76)⟩,Z1861,Z2990,(R (R (R Z4827 u8 8) u72 72) u96 96)⟩,⟨(R Z1143 u88 88),Z2183,Z3323,Z5431⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6532 u64 64),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1461 u84 84) u96 96) u124 124),(R u113 Z2520 113),Z3878⟩,⟨⟨(R u65 Z446 65),(R Z6838 u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1756,Z2777,(R Z4592 u103 103)⟩,⟨⟨(R Z930 u84 84),Z7706,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1934,Z3041,(R (R Z4847 u8 8) u72 72)⟩,⟨(R Z1199 u88 88),Z2224,Z3451,Z5754⟩⟩,⟨⟨⟨Z87,Z6596,Z87,Z87⟩,Z1500,(R u113 Z2557 113),(R (R (R Z4005 u8 8) u72 72) u96 96)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z7009 u44 44),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1800,(R Z2839 u103 103),(R (R (R Z4756 u8 8) u72 72) u78 78)⟩,⟨⟨(R u20 Z993 20),(R (R Z7753 u44 44) u64 64),(R u20 Z993 20),(R u20 Z993 20)⟩,Z1984,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z4868 u8 8) u72 72) u103 103)⟩,⟨Z1307,(R u45 Z2306 45),Z3615,Z6016⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6652 u44 44) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1554 29),(R u113 Z2615 113),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u79 Z556 79),Z7495,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1834,(R u113 Z2921 113),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨(R u20 Z1009 20),(R (R Z7822 u44 44) u64 64),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u109 Z2110 109),Z3207,(R (R Z4892 u8 8) u72 72)⟩,⟨Z1353,(R (R Z2381 u78 78) u112 112),Z3708,Z6156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6436,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1410,(R u113 Z2506 113),Z3823⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z6805 u64 64),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u113 (R u65 Z1704 65) 113),(R u120 Z2762 120),Z4422⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z7612 u44 44),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1866,(R Z2994 u124 124),(R (R Z4831 u8 8) u72 72)⟩,⟨(R Z1147 u88 88),Z2187,Z3337,Z5453⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6548,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 Z1483 29),(R u49 Z2527 49),Z3882⟩,⟨⟨Z478,Z6842,Z478,Z478⟩,Z1761,Z2785,(R Z4624 u103 103)⟩,⟨⟨Z934,(R Z7722 u64 64),Z934,Z934⟩,Z1943,Z3045,(R (R (R (R Z4851 u8 8) u72 72) u96 96) u103 103)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z2235,Z3458,Z5960⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6604 u44 44),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1504 29),(R u49 Z2579 49),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z7165,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R Z1814 u103 103),(R u120 Z2872 120),(R (R (R (R Z4760 u8 8) u72 72) u78 78) u103 103)⟩,⟨⟨(R u20 Z997 20),(R Z7775 u64 64),(R u20 Z997 20),(R u20 Z997 20)⟩,Z2001,(R u109 (R u93 Z3141 93) 109),(R (R Z4874 u8 8) u72 72)⟩,⟨Z1329,(R u109 Z2315 109),Z3632,Z6036⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6668,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R u29 Z1566 29),(R u60 (R u20 Z2648 20) 60),(R Z4136 u78 78)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z7516,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,Z1849,(R u113 Z2934 113),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),Z7835,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2122 109),(R Z3234 u64 64),(R (R Z4903 u8 8) u72 72)⟩,⟨Z1357,(R u45 Z2385 45),Z3733,Z6204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6500,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1414,(R u113 Z2510 113),Z3861⟩,⟨⟨Z300,Z6812,Z300,Z300⟩,Z1735,Z2769,Z4463⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7631 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1870,Z2999,(R (R Z4837 u8 8) u72 72)⟩,⟨Z1167,Z2209,Z3352,(R Z5543 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6564,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1488 93),(R u113 Z2549 113),(R (R (R Z3978 u8 8) u72 72) u78 78)⟩,⟨⟨(R u76 Z489 76),(R Z6856 u44 44),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1770,(R Z2810 u56 56),(R Z4648 u103 103)⟩,⟨⟨Z979,Z7733,Z979,Z979⟩,Z1963,(R Z3049 u124 124),(R (R (R Z4857 u8 8) u72 72) u96 96)⟩,⟨(R u29 Z1266 29),Z2240,Z3506,Z5992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6620,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1508 29),(R u49 Z2591 49),(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z7313 u44 44),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1819,(R u120 Z2880 120),(R (R (R Z4766 u8 8) u72 72) u78 78)⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z7789,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,Z2035,Z3158,(R (R (R (R Z4878 u8 8) u72 72) u103 103) u112 112)⟩,⟨Z1341,(R u109 Z2320 109),Z3642,Z6080⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6684,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1592 93),(R u49 Z2682 49),(R Z4156 u78 78)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z7550 u44 44),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,Z1853,(R u60 Z2958 60),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z1095,(R Z7848 u64 64),Z1095,Z1095⟩,(R (R Z2157 u44 44) u46 46),Z3259,(R Z5106 u78 78)⟩,⟨Z1369,(R u109 Z2420 109),Z3759,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6516,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u60 (R u20 Z1422 20) 60),(R u113 Z2515 113),Z3873⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6830,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1750,(R u120 Z2773 120),(R (R Z4524 u96 96) u103 103)⟩,⟨⟨Z908,(R Z7696 u64 64),Z908,Z908⟩,(R u109 Z1906 109),(R u60 Z3009 60),(R (R (R Z4841 u8 8) u72 72) u103 103)⟩,⟨(R Z1195 u88 88),(R Z2214 u44 44),Z3413,(R Z5708 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6580,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1493 93),(R u113 Z2553 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R u76 Z501 76),(R (R Z6868 u44 44) u64 64),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1787,(R u120 Z2820 120),Z4692⟩,⟨⟨Z988,Z7742,Z988,Z988⟩,Z1974,(R u60 Z3061 60),(R (R Z4861 u8 8) u72 72)⟩,⟨(R u93 Z1292 93),(R u76 Z2277 76),Z3589,(R Z6003 u44 44)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6636 u44 44),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1533 93),(R u113 Z2605 113),(R (R (R Z4031 u8 8) u72 72) u112 112)⟩,⟨⟨(R u76 Z548 76),(R (R Z7382 u44 44) u64 64),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1825,(R u120 (R Z2890 u88 88) 120),(R (R (R Z4802 u8 8) u72 72) u96 96)⟩,⟨⟨(R u20 Z1005 20),(R (R Z7802 u44 44) u64 64),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3195,(R (R (R Z4884 u8 8) u72 72) u112 112)⟩,⟨Z1346,(R u109 (R Z2328 u77 77) 109),Z3680,(R Z6100 u64 64)⟩⟩,⟨⟨⟨Z247,(R Z6700 u64 64),Z247,Z247⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2720 113),Z4318⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z7565 u64 64),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,Z1857,Z2978,(R (R (R Z4821 u8 8) u72 72) u112 112)⟩,⟨(R u24 Z1108 24),Z2173,(R u120 Z3292 120),(R (R Z5141 u78 78) u96 96)⟩,⟨Z1394,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3764,(R Z6400 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6424 u44 44),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1406,(R u49 Z2491 49),Z3813⟩,⟨⟨(R Z270 u8 8),(R Z6799 u44 44),(R Z270 u8 8),(R Z270 u8 8)⟩,(R u49 (R u1 Z1679 1) 49),Z2751,(R Z4391 u103 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7605 u44 44),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1862,Z2991,(R (R Z4828 u8 8) u72 72)⟩,⟨(R Z1144 u88 88),Z2184,Z3325,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6536,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1472 29),(R u113 Z2521 113),Z3879⟩,⟨⟨(R Z455 u77 77),Z6839,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1758,Z2778,Z4596⟩,⟨⟨(R Z931 u84 84),(R Z7711 u64 64),(R Z931 u84 84),(R Z931 u84 84)⟩,Z1936,Z3042,(R (R Z4848 u8 8) u72 72)⟩,⟨Z1200,Z2225,Z3452,(R Z5827 u103 103)⟩⟩,⟨⟨⟨Z88,(R Z6599 u64 64),Z88,Z88⟩,(R u29 Z1501 29),(R u113 Z2558 113),(R (R (R Z4006 u8 8) u72 72) u96 96)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z7011,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1811,(R u120 Z2867 120),(R (R (R (R Z4757 u8 8) u72 72) u78 78) u96 96)⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z7758 u64 64),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,Z1987,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z4869 u8 8) u72 72)⟩,⟨Z1310,(R (R u45 Z2312 45) u46 46),Z3618,Z6020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6656,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1555 29),(R u113 Z2616 113),(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u79 Z557 79),Z7498,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1837,(R u113 Z2927 113),(R (R (R Z4808 u8 8) u72 72) u112 112)⟩,⟨⟨(R u93 Z1070 93),(R Z7825 u44 44),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2115 109),Z3208,(R (R Z4893 u8 8) u72 72)⟩,⟨Z1354,Z2382,Z3710,(R Z6168 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6440,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1411,(R u113 Z2507 113),Z3824⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z6807,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u113 (R u65 Z1705 65) 113),(R u120 Z2763 120),Z4423⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z7617 u44 44) u64 64),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,Z1867,(R Z2995 u124 124),(R (R Z4832 u8 8) u72 72)⟩,⟨Z1148,Z2188,Z3339,(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6552,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1484 93),(R u49 Z2528 49),Z3885⟩,⟨⟨(R Z480 u12 12),Z6848,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1762,Z2787,(R Z4628 u103 103)⟩,⟨⟨Z936,Z7725,Z936,Z936⟩,Z1951,(R Z3046 u124 124),(R (R (R Z4852 u8 8) u72 72) u96 96)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z2237,Z3488,Z5968⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6608,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1505 29),(R u49 Z2587 49),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u76 Z541 76),(R Z7265 u44 44),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1815,(R u120 Z2874 120),(R (R (R Z4761 u8 8) u72 72) u78 78)⟩,⟨⟨(R u20 Z998 20),(R Z7776 u44 44),(R u20 Z998 20),(R u20 Z998 20)⟩,Z2003,(R u109 (R u93 Z3147 93) 109),(R (R Z4875 u8 8) u72 72)⟩,⟨Z1330,(R u109 Z2316 109),Z3633,Z6052⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z6672 u64 64),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u29 Z1568 29),(R u120 Z2660 120),(R Z4140 u78 78)⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z7532 u44 44),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,Z1850,Z2942,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),(R Z7841 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2133,(R Z3235 u64 64),(R Z5090 u78 78)⟩,⟨Z1358,(R u45 Z2393 45),Z3735,(R Z6208 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6504,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u60 Z1417 60),(R u113 Z2511 113),Z3864⟩,⟨⟨(R Z323 u8 8),Z6815,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1736,Z2770,Z4487⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7688,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1871,(R u60 Z3002 60),(R (R (R Z4838 u8 8) u72 72) u96 96)⟩,⟨Z1186,(R Z2210 u44 44),Z3373,(R Z5559 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6568 u64 64),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1489 93),(R u113 Z2550 113),(R (R (R Z3979 u8 8) u72 72) u78 78)⟩,⟨⟨Z495,Z6857,Z495,Z495⟩,Z1782,(R u120 Z2815 120),(R Z4656 u112 112)⟩,⟨⟨Z980,(R Z7734 u44 44),Z980,Z980⟩,Z1971,(R Z3050 u124 124),(R (R (R Z4858 u8 8) u72 72) u96 96)⟩,⟨(R u93 Z1281 93),Z2241,Z3564,Z5996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6624,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1509 29),(R u113 Z2602 113),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z7343,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1821,(R u120 Z2883 120),(R (R (R Z4767 u8 8) u72 72) u78 78)⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z7797 u44 44),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,Z2041,(R (R Z3179 u46 46) u64 64),(R (R (R Z4881 u8 8) u72 72) u103 103)⟩,⟨Z1342,(R u109 Z2322 109),Z3644,Z6088⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6688 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 (R u79 Z1593 79) 93),(R u113 Z2708 113),(R Z4164 u78 78)⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R (R Z7551 u44 44) u64 64),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,Z1854,(R u60 Z2959 60),(R (R (R Z4818 u8 8) u72 72) u103 103)⟩,⟨⟨(R u24 Z1098 24),(R Z7852 u64 64),(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R (R Z2159 u44 44) u46 46),Z3260,(R (R Z5107 u78 78) u103 103)⟩,⟨Z1380,(R u109 (R u79 Z2421 79) 109),Z3760,Z6256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6520,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u60 Z1426 60),(R u113 Z2516 113),Z3874⟩,⟨⟨(R u1 Z408 1),Z6831,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1751,(R u120 Z2774 120),(R Z4546 u96 96)⟩,⟨⟨Z926,Z7697,Z926,Z926⟩,(R u109 Z1917 109),Z3018,(R (R Z4842 u8 8) u72 72)⟩,⟨(R Z1196 u88 88),Z2217,Z3424,(R (R Z5709 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6584,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1495 93),(R u113 Z2554 113),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z505,(R Z6873 u64 64),Z505,Z505⟩,Z1788,(R u120 Z2822 120),(R (R (R Z4753 u8 8) u72 72) u78 78)⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z7745,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,Z1975,(R u60 Z3067 60),(R (R (R Z4863 u8 8) u72 72) u112 112)⟩,⟨(R u93 Z1293 93),(R u76 Z2283 76),Z3591,(R Z6004 u44 44)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6644 u44 44),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1535 93),(R u113 Z2612 113),(R (R (R Z4032 u8 8) u72 72) u112 112)⟩,⟨⟨(R u79 Z550 79),(R Z7387 u64 64),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1828,(R u120 (R Z2891 u88 88) 120),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z7807 u64 64),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,Z2083,Z3202,(R (R Z4887 u8 8) u72 72)⟩,⟨Z1347,(R u109 Z2360 109),Z3689,Z6132⟩⟩,⟨⟨⟨Z255,Z6704,Z255,Z255⟩,Z1659,(R u113 Z2726 113),Z4320⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z7580,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,Z1858,Z2979,(R (R Z4824 u8 8) u72 72)⟩,⟨(R u24 Z1111 24),Z2174,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z5146 u78 78) u96 96)⟩,⟨Z1395,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3765,Z6408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6428,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1407,(R u49 Z2495 49),Z3816⟩,⟨⟨Z283,Z6800,Z283,Z283⟩,(R u113 (R u65 Z1695 65) 113),Z2754,(R Z4392 u103 103)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z7606,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1863,Z2992,(R (R Z4829 u8 8) u72 72)⟩,⟨(R Z1145 u88 88),Z2185,Z3331,Z5441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6540,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1473 29),(R u49 Z2523 49),Z3880⟩,⟨⟨Z459,Z6840,Z459,Z459⟩,Z1759,Z2779,Z4600⟩,⟨⟨(R Z932 u84 84),(R Z7712 u44 44),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1937,Z3043,(R (R (R Z4849 u8 8) u72 72) u96 96)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z2229,Z3454,Z5852⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6600 u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1502 29),Z2575,(R (R (R Z4007 u8 8) u72 72) u96 96)⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z7017 u44 44),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,(R Z1812 u103 103),(R u120 Z2868 120),(R (R (R Z4758 u8 8) u72 72) u78 78)⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z7769 u44 44),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,Z1996,(R u45 (R u29 Z3115 29) 45),(R (R Z4870 u8 8) u72 72)⟩,⟨Z1317,(R u109 Z2313 109),Z3619,Z6024⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6660,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1557 29),(R u113 Z2617 113),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z7500 u64 64),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1845,(R u113 Z2928 113),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7831 u44 44) u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2116 109),Z3209,(R (R (R Z4896 u8 8) u72 72) u112 112)⟩,⟨Z1355,(R u45 Z2383 45),Z3715,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6448 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1412,(R u113 Z2508 113),Z3854⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z6810,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,Z1712,(R u120 Z2764 120),(R Z4426 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7622 u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1868,(R Z2996 u124 124),(R (R (R Z4833 u8 8) u72 72) u112 112)⟩,⟨(R u24 Z1155 24),Z2189,Z3341,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6556,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1485 93),(R u49 Z2530 49),Z3886⟩,⟨⟨(R Z483 u12 12),(R Z6849 u44 44),(R Z483 u12 12),(R Z483 u12 12)⟩,Z1763,Z2803,(R Z4643 u103 103)⟩,⟨⟨(R u20 Z941 20),(R Z7731 u64 64),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1961,(R Z3047 u124 124),(R (R (R Z4853 u8 8) u72 72) u96 96)⟩,⟨Z1254,Z2238,Z3498,Z5980⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6612,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1506 29),(R u49 Z2589 49),(R (R (R Z4018 u8 8) u72 72) u103 103)⟩,⟨⟨(R u76 Z542 76),(R (R Z7277 u44 44) u64 64),(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1817 u103 103),(R u120 Z2877 120),(R (R (R Z4762 u8 8) u72 72) u78 78)⟩,⟨⟨(R u20 Z999 20),(R (R Z7781 u44 44) u64 64),(R u20 Z999 20),(R u20 Z999 20)⟩,Z2030,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4876 u8 8) u72 72) u103 103)⟩,⟨Z1335,(R u109 Z2318 109),Z3635,Z6060⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6676,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u93 Z1590 93),(R u120 Z2666 120),(R Z4144 u78 78)⟩,⟨⟨(R u76 Z600 76),(R Z7539 u44 44),(R u76 Z600 76),(R u76 Z600 76)⟩,Z1851,Z2946,(R (R (R Z4815 u8 8) u72 72) u96 96)⟩,⟨⟨(R u93 Z1088 93),(R Z7842 u64 64),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2136,Z3242,(R (R Z5091 u78 78) u96 96)⟩,⟨Z1359,(R u45 Z2394 45),Z3756,Z6212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6508 u44 44),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z1418 20),(R u113 Z2512 113),Z3866⟩,⟨⟨(R u79 Z340 79),(R Z6817 u64 64),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1737,(R u120 Z2771 120),Z4507⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7689,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 Z1873 45),(R u60 Z3005 60),(R (R Z4839 u8 8) u72 72)⟩,⟨Z1190,(R Z2211 u44 44),Z3382,(R Z5606 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6572,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1490 93),(R u113 Z2551 113),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u76 Z499 76),(R Z6862 u64 64),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1783,(R u120 Z2817 120),Z4668⟩,⟨⟨(R Z985 u84 84),Z7735,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1972,(R u60 Z3054 60),(R (R Z4859 u8 8) u72 72)⟩,⟨(R u93 Z1286 93),Z2270,Z3566,Z6000⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6628 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1510 29),(R u113 Z2603 113),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u76 Z546 76),(R Z7370 u44 44),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1822,(R u120 (R Z2888 u88 88) 120),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u20 Z1003 20),(R Z7798 u44 44),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R (R Z2053 u8 8) u56 56),(R (R Z3181 u46 46) u64 64),(R (R (R Z4882 u8 8) u72 72) u103 103)⟩,⟨Z1343,(R u109 Z2323 109),Z3645,Z6092⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6692,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1594 93),(R u113 Z2713 113),(R Z4168 u78 78)⟩,⟨⟨(R u76 Z606 76),Z7554,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1855,(R u60 Z2962 60),(R (R Z4819 u8 8) u72 72)⟩,⟨Z1105,Z2164,Z3261,(R (R Z5138 u78 78) u96 96)⟩,⟨Z1382,(R u109 (R u79 Z2424 79) 109),Z3762,(R Z6268 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6524,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u60 (R u20 Z1431 20) 60),(R u113 Z2518 113),Z3875⟩,⟨⟨(R u1 Z415 1),(R Z6832 u44 44),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1753,(R u120 Z2775 120),(R Z4547 u96 96)⟩,⟨⟨Z927,Z7699,Z927,Z927⟩,(R Z1920 u103 103),Z3037,(R (R Z4843 u8 8) u72 72)⟩,⟨(R Z1197 u88 88),Z2220,Z3427,(R (R Z5717 u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6588,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1497 93),(R u113 Z2555 113),(R (R Z3997 u8 8) u72 72)⟩,⟨⟨Z512,Z6876,Z512,Z512⟩,Z1789,Z2828,(R (R (R Z4754 u8 8) u72 72) u78 78)⟩,⟨⟨(R u20 Z991 20),(R Z7748 u44 44),(R u20 Z991 20),(R u20 Z991 20)⟩,Z1976,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z4866 u8 8) u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z2289 u112 112) u124 124),Z3613,Z6008⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6648 u44 44),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1552 u78 78) u96 96),(R u113 Z2613 113),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u79 Z551 79),Z7490,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1830,(R u120 (R Z2892 u88 88) 120),(R (R (R Z4805 u8 8) u72 72) u103 103)⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z7810,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,(R u45 Z2084 45),Z3205,(R (R Z4888 u8 8) u72 72)⟩,⟨Z1348,(R u109 Z2361 109),Z3690,Z6136⟩⟩,⟨⟨⟨Z256,(R Z6708 u64 64),Z256,Z256⟩,(R u49 (R u1 Z1669 1) 49),Z2731,(R Z4339 u103 103)⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z7582,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,Z1859,Z2982,(R (R Z4825 u8 8) u72 72)⟩,⟨Z1140,Z2176,Z3317,(R (R Z5171 u78 78) u103 103)⟩,⟨Z1401,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3773,Z6412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17144 ok17144)
