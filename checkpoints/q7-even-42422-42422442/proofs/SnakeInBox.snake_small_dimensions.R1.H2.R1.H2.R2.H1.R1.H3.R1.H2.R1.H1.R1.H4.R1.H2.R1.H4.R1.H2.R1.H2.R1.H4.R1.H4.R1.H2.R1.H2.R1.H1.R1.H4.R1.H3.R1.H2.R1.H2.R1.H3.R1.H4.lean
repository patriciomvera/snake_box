import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s40648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 14496366680) (lf 57349)) (node (lf 101715094446217) (lf 1144037459110920259) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 7896161332227578953792) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 1130533261190987832) (lf 17114587351) (lf 17114587351))) (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 1026915284114751620) (lf 9371954874934276915216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614411) (lf 828747552983023628) (lf 614411) (lf 614411)) (node (lf 197919140266084) (lf 1108016360619688046) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 6346382602072256233604) (lf 878296495538143256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964941) (lf 6420223628153316507676) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309199059) (lf 936833944576983060) (lf 16309199059) (lf 16309199059)) (node (lf 134706416615636) (lf 972854491231944716) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1677893651) (lf 963877533915988008) (lf 1677893651) (lf 1677893651)) (node (lf 7852204053) (lf 7084324435803647606824) (lf 7852204053) (lf 7852204053)) (node (lf 48934106603545) (lf 747687700647411739) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408145) (lf 101165136543766) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3211591) (lf 9002758795676143108132) (lf 1204363)) (node (lf 1302683) (lf 7084252365015470014480) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 138005084799003) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1130533261996294212) (lf 1925349) (lf 1925349))) (node (node (lf 11342520455) (lf 3211639) (lf 11342520455) (lf 11342520455)) (node (lf 26940786663461) (lf 7895918115857467949080) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124496039062568972) (lf 1098963530625744908) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742797) (lf 90169080578056) (lf 7315742797) (lf 7315742797))) (node (node (lf 87420906365063) (lf 756694358065217564) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062944631225090188) (lf 8264925057125391384604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 85222217875478) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443449529) (lf 114358739402766) (lf 16443449529) (lf 16443449529))) (node (node (lf 702645114753925252) (lf 1008900880973979692) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1396180759831953430) (lf 7822338313941447966760) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1777877) (lf 91262686642203) (lf 1777877) (lf 1777877)) (node (lf 3408159) (lf 7674674279463350894614) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 828753594659766310) (lf 4630814725)) (node (lf 1302559) (lf 6420223621556246741008) (lf 1302559) (lf 1302559)) (node (lf 14295867589) (lf 137997836484616) (lf 14295867589) (lf 14295867589)) (node (lf 7852597349) (lf 1071965573368102982) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3473791) (lf 13624254603) (lf 13624254603)) (node (lf 31339370061833) (lf 9371720692151699734552) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854107422429315212) (lf 137998239137806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 7969741112153366380552) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361898505) (lf 1008913529384468508) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122169894) (lf 6420223629252828135454) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003002018649834291348) (lf 1130537656955863062) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555360443678910) (lf 78072305287182) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118207768879251) (lf 918841539252813888) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 7822284272944942678060) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1098969578946330662) (lf 1810587) (lf 1810587)) (node (lf 3457321) (lf 11140923430) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764803079) (lf 3293529) (lf 107759119401008) (lf 4764803079)) (node (lf 1351843) (lf 7895990169053459496976) (lf 1351843) (lf 1351843)) (node (lf 14564253893) (lf 1130537656016338952) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 1071975468972752984) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 864770297789153296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 7896161310237346398232) (lf 3154485291) (lf 3154485291)) (node (lf 6510223377) (lf 1098963530759962638) (lf 6510223377) (lf 6510223377)) (node (lf 7986896979) (lf 675616913140924428) (lf 7986896979) (lf 7986896979))) (node (node (lf 79724123619464) (lf 963877533244899358) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737416622125) (lf 8264925058224903012382) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415303) (lf 16845946950) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 1008918477656555596) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 8265006131814288850990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 129752774836272) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 114361557975096) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 15838576744) (lf 286727)) (node (lf 828746454143238280) (lf 6198790635077291409424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 9371909865326282195008) (lf 17114325167) (lf 17114325167)) (node (lf 6510338137) (lf 1130538758749208632) (lf 6510338137) (lf 6510338137))) (node (node (lf 22541129293831) (lf 3211625) (lf 22541129293831) (lf 22541129293831)) (node (lf 3154436103) (lf 6420169582758764707864) (lf 3154436103) (lf 3154436103)) (node (lf 1053954476615417994) (lf 891797947766325260) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 197919140266024) (lf 78074452492296) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 7527046286980775231620) (lf 864774695835664408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 7895963154052764991516) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 137998642249748) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086116386390102) (lf 666610813397794830) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1677893637) (lf 1144006672784883747) (lf 1677893637) (lf 1677893637)) (node (lf 169332575764500) (lf 8264916056523206393896) (lf 169332575764500) (lf 169332575764500)) (node (lf 1549287205854937112) (lf 90170355744804) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3195157) (lf 10067181590) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3375437) (lf 972867685371478052) (lf 1597587)) (node (lf 1279038238836817932) (lf 8264843985735028801552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 680003) (lf 1130481580922486792) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1130537660042870852) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061863) (lf 6420223625954293252120) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886871693) (lf 698139315632504846) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 108860778528776) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911367) (lf 878297595318222876) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 8265006121918684200988) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 882790749182656534) (lf 117112149942421) (lf 117112149942421)) (node (lf 135256306548920) (lf 134149948997646) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 954848892909928580) (lf 1144021519279570988) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466969) (lf 7896161319033439420456) (lf 466969) (lf 466969)) (node (lf 15101272217) (lf 882796796832153638) (lf 15101272217) (lf 15101272217)) (node (lf 3522847) (lf 101166076067876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 91266444820518) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 8264898028930557345808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14295801989) (lf 1130511267736879112) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 1107994367903711259) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3277185) (lf 1155085) (lf 1155085)) (node (lf 89462576903014139050622984) (lf 7895990173451506008088) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436399631) (lf 891797947900542990) (lf 5436399631) (lf 5436399631)) (node (lf 16040911023) (lf 972852292208689160) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 774708756708950046) (lf 44533509398541) (lf 44533509398541)) (node (lf 96218744414351) (lf 7895963155152276619294) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587159) (lf 11141341222) (lf 48934106587159) (lf 48934106587159)) (node (lf 1040481) (lf 82473304375316) (lf 1040481) (lf 1040481))) (node (node (lf 118208171532435) (lf 963875879145439267) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 101158828245019) (lf 1826971) (lf 1826971)) (node (lf 3506477) (lf 12348489776) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 118754235842608) (lf 2617434119)) (node (lf 1351717) (lf 7822284257551779889168) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 698139315498287116) (lf 14564253833) (lf 14564253833)) (node (lf 7047274535) (lf 1130538760896692312) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 954870333050617872) (lf 95118293049483) (lf 95118293049483)) (node (lf 7181033515) (lf 9371909843336049639448) (lf 7181033515) (lf 7181033515)) (node (lf 14027432081) (lf 1130485979774369812) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 101164465455116) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941237384) (lf 1144001175226966046) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737416622097) (lf 7896071241543333707806) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116164759) (lf 14496784472) (lf 135804116164759) (lf 135804116164759)) (node (lf 3547567) (lf 738671705970737172) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846101) (lf 1144026468625399884) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565801250972) (lf 8265060175009817395246) (lf 105565801250972) (lf 105565801250972)) (node (lf 794719) (lf 134150821412912) (lf 794719) (lf 794719)) (node (lf 3473717) (lf 135252279214136) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 135255903092846) (lf 1138821)) (node (lf 972878684850667656) (lf 7822104113566684741648) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543153) (lf 8265105227498765598796) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095064) (lf 936856480001851419) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9740061028098481635332) (lf 3342697) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005338443943) (lf 8264843990133075312664) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 972862741059141644) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 7969633025762309292040) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 25839664226315) (lf 954870333587488792) (lf 25839664226315) (lf 25839664226315)) (node (lf 11068532859376786243596) (lf 7084324429206577840156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 64327135158341) (lf 1130537656821645332) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783959) (lf 6789077437138304417806) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980732527781374738436) (lf 783720904101576748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7986421799) (lf 7895990182247599030312) (lf 7986421799) (lf 7986421799)) (node (lf 14564384981) (lf 1130512369127571492) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 6125057705276382412822) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1098968476816900132) (lf 1409359877)) (node (lf 121506572181645) (lf 6420178585559972954128) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 10402988040) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 936857584546742342) (lf 1990891) (lf 1990891))) (node (node (lf 10268844169) (lf 3441021) (lf 10268844169) (lf 10268844169)) (node (lf 57728185999399) (lf 7895963151853741735960) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323533) (lf 1130485979371716622) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 129751499767816) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206245908618) (lf 918841536836894748) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189316623) (lf 8265060165114212745244) (lf 26941189316623) (lf 26941189316623)) (node (lf 134705007206597) (lf 936833944711200790) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056435) (lf 7969732108252646506510) (lf 2056435) (lf 2056435))) (node (node (lf 2080579607) (lf 918841538044854318) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 9371909852132142661672) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 936839992360697894) (lf 680011) (lf 680011)) (node (lf 3309861) (lf 118758262374436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 9002839861568947552294) (lf 11074183301)) (node (lf 105014031999119) (lf 7527046280379342618640) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 1130522262853320712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 138002668781648) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 734173610343907344) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716168335497) (lf 7822284261949826400280) (lf 101716168335497) (lf 101716168335497)) (node (lf 7449665551) (lf 972862741193359374) (lf 7449665551) (lf 7449665551)) (node (lf 16040960209) (lf 1107960283043069960) (lf 16040960209) (lf 16040960209))) (node (node (lf 82209907429028706310520840) (lf 878297595452440606) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131404458746023) (lf 7084324430306089467934) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426781003847) (lf 2056240) (lf 65426781003847) (lf 65426781003847)) (node (lf 211114689036352) (lf 90169885884436) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 963857191877664914) (lf 1008911876090232867) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564851) (lf 8265096202707324796972) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 108862053597232) (lf 2056395) (lf 2056395)) (node (lf 3440943) (lf 14496235568) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 7969885260326791331908) (lf 10134560903)) (node (lf 95119098552453) (lf 7896125277042280857616) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564335753) (lf 9395462156) (lf 14564335753) (lf 14564335753)) (node (lf 6912794663) (lf 138004682096744) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787525) (lf 1008913528579162128) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452171) (lf 6420178592157042720796) (lf 11745452171) (lf 11745452171)) (node (lf 1712273) (lf 1130494775867523092) (lf 1712273) (lf 1712273)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 783718705078321192) (lf 5570207763) (lf 5570207763)) (node (lf 35737416572945) (lf 8265060166213724373022) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002144061571270) (lf 15838961772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 747678908983590932) (lf 3293449) (lf 3293449))) (node (node (lf 10330573028832560988168) (lf 1144030862041055299) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592287) (lf 9371900848231422787630) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 882806692436803640) (lf 8523604055) (lf 8523604055)) (node (lf 3408183) (lf 134153572876356) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 7305658340891777351716) (lf 1138823)) (node (lf 253979) (lf 5829873768000938803216) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 9371909876321398472788) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 1130522266879852612) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3309933) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 6420178589958019465240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 1062934733606715404) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 666607514862911496) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154370575) (lf 1008913529116033048) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 9371720694350722990108) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610133) (lf 738675561106538518) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144050111280365782) (lf 91268994875406) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 86321931657349) (lf 918828892922937388) (lf 86321931657349) (lf 86321931657349)) (node (lf 1396149973103722518) (lf 7822284270745919422504) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1777879) (lf 1130533259848810532) (lf 1777879) (lf 1777879)) (node (lf 3473693) (lf 828744798566744086) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 891802893152731172) (lf 2483134469)) (node (lf 990878240020267148) (lf 7895918111459421437968) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 747672307484549128) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990819) (lf 108862053875782) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 57727649128485) (lf 7527046284777389129752) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898132676) (lf 747675606019432462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049810471) (lf 8265105201110486532124) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117540287063797563540) (lf 137998776467478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 828740400520232974) (lf 2089087) (lf 2089087))) (node (node (lf 2080563219) (lf 1144009973803499566) (lf 2080563219) (lf 2080563219)) (node (lf 12953526441) (lf 7895990184446622285868) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 1062940781927301158) (lf 1827037) (lf 1827037)) (node (lf 3309863) (lf 135250937036836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3178841) (lf 972878680487821360) (lf 1105927)) (node (lf 999903581552459918) (lf 9371720687753653223440) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15503909063) (lf 1130533257969762312) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 1130538760359821392) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 774698305241579536) (lf 42334217707533) (lf 42334217707533)) (node (lf 828755251310133384) (lf 7822338305145354944536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12322920488879004368910) (lf 1062934733740933134) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15973843152) (lf 78074720927756) (lf 15973843152) (lf 15973843152))) (node (node (lf 79724190736521) (lf 918821190502998046) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071952929991475342) (lf 9371720695450234617886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151174) (lf 13154607172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 1144019869408149568) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 9371954890327439704108) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 118757658394672) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 16375513136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 774711505958748292) (lf 8265096187314162008080) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118761216065672) (lf 747682759690207244) (lf 118761216065672) (lf 118761216065672)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 878287699444989976) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 7895918118056491204636) (lf 26941055131685) (lf 26941055131685)) (node (lf 7718215763) (lf 882790749048438804) (lf 7718215763) (lf 7718215763)) (node (lf 958565) (lf 8707601870102859120652) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 918826693899681832) (lf 14161207443) (lf 14161207443)) (node (lf 16308920467) (lf 8265105202209998159902) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 16846323828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 828743702276407316) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507029) (lf 1144031961552699459) (lf 119307280507029) (lf 119307280507029)) (node (lf 1040447) (lf 7822338327135587500096) (lf 1040447) (lf 1040447)) (node (lf 8523603999) (lf 936849887965347896) (lf 8523603999) (lf 8523603999)) (node (lf 3359035) (lf 135253218738246) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 129756868477016) (lf 286725)) (node (lf 119307280490633) (lf 1144037463741677664) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 8265096213702441074752) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 1071957876786708536) (lf 14967038111) (lf 14967038111))) (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368103) (lf 5829873772398985314328) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760168) (lf 1130538762373087342) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7526974222789667537028) (lf 783715955561054232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 7084306414808068325404) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1130517865612050452) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7674674273965792755724) (lf 2023543) (lf 2023543))) (node (node (lf 1946329107) (lf 1008898686447255592) (lf 1946329107) (lf 1946329107)) (node (lf 7852040213) (lf 7527046293573482151976) (lf 7852040213) (lf 7852040213)) (node (lf 53332287348761) (lf 747687708499165220) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457297) (lf 108861718052886) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3260743) (lf 828752495148138532) (lf 1335435)) (node (lf 1269907) (lf 7526974222785304559632) (lf 1269907) (lf 1269907)) (node (lf 565315) (lf 698134917183275016) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1071964473856475204) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174565) (lf 8264852997332330070040) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124497688531337228) (lf 1130537656284774412) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315693645) (lf 91268592222216) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387271) (lf 878294296783290396) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763674252) (lf 9371729701549977747484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308434414017740820) (lf 137998776008726) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16510779608) (lf 118756785979406) (lf 16510779608) (lf 16510779608))) (node (node (lf 7822122132367603810436) (lf 1008913530458210348) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 7896125290236420390952) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 91269867372582) (lf 14564368537) (lf 14564368537)) (node (lf 3440927) (lf 7969930271034297679894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 882796790993518630) (lf 9463472261)) (node (lf 34636696838159) (lf 7084306408210998558736) (lf 34636696838159) (lf 34636696838159)) (node (lf 15369609413) (lf 828747552714588168) (lf 15369609413) (lf 15369609413)) (node (lf 7047258181) (lf 1130534361642156102) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 57728186064937) (lf 7084333434206809341976) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898083468) (lf 1130504671069667342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 747672311913824264) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398543) (lf 1144000075715338268) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957880799342247591950) (lf 7084306415907579953182) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1761367) (lf 1130538756467507222) (lf 1761367) (lf 1761367)) (node (lf 1148555360443547838) (lf 7674674275065304383502) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 87421443301511) (lf 954868685058244672) (lf 87421443301511) (lf 87421443301511)) (node (lf 352283) (lf 7896071249239915102252) (lf 352283) (lf 352283)) (node (lf 1827027) (lf 1130537658029604902) (lf 1827027) (lf 1827027)) (node (lf 3375405) (lf 129753513033766) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 972886377069330480) (lf 1543626759)) (node (lf 1368227) (lf 8264925050528321617936) (lf 1368227) (lf 1368227)) (node (lf 13356277897) (lf 1107970729612066824) (lf 13356277897) (lf 13356277897)) (node (lf 7449944167) (lf 1130534362850115672) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 878307490117713936) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251147) (lf 8265096191712208519192) (lf 3020251147) (lf 3020251147)) (node (lf 53331750395921) (lf 1107970730014720014) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 7674521151578461880332) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 1008895937332641822) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189365777) (lf 9371729702649489375262) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441649815) (lf 13959913552) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 134150351650836) (lf 3449251) (lf 3449251))) (node (node (lf 48932092846103) (lf 1008918473160097859) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 9371810776238875213870) (lf 12953559213) (lf 12953559213)) (node (lf 1008927826794610844) (lf 138004547862576) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375413) (lf 118759604551736) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548871) (lf 3440961) (lf 16375513192) (lf 548871)) (node (lf 972861642219094152) (lf 6420151563962208682000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (node (lf 6510288977) (lf 891820483057057819) (lf 6510288977) (lf 6510288977))) (node (node (lf 22541666230281) (lf 3228009) (lf 22541666230281) (lf 22541666230281)) (node (lf 6912598055) (lf 7084252369413516525592) (lf 6912598055) (lf 6912598055)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 197919140249640) (lf 6124958618387998687240) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 7527046286980976582788) (lf 878307490654584856) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11068262641749675245580) (lf 8264898035527627112476) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8929188018558074372242) (lf 1130533258775068692) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783987) (lf 82472901722126) (lf 17114783987) (lf 17114783987))) (node (node (lf 5704458261) (lf 1144006675268616232) (lf 5704458261) (lf 5704458261)) (node (lf 169332575600660) (lf 9371720700947792756776) (lf 169332575600660) (lf 169332575600660)) (node (lf 1549291054346977304) (lf 137999715532836) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3375385) (lf 130851950936086) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 90166933192740) (lf 7158066364012550996100)) (node (lf 156132597514260) (lf 9371648630159615164432) (lf 156132597514260) (lf 156132597514260)) (node (lf 1614019) (lf 698139315229851656) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1107993268392067099) (lf 1990887) (lf 1990887))) (node (node (lf 10268778629) (lf 3375485) (lf 10268778629) (lf 10268778629)) (node (lf 26940786663433) (lf 7084306412609045069848) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 1130484879860072462) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 114358336749576) (lf 15906726061) (lf 15906726061))) (node (node (lf 6420178585566483398790) (lf 864780749122306076) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349415) (lf 9371810766343270563868) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771141) (lf 1130511268676403222) (lf 134704738771141) (lf 134704738771141)) (node (lf 16510550200) (lf 135249460641806) (lf 16510550200) (lf 16510550200))) (node (node (lf 954848893111279748) (lf 864786796906020910) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 4362543145) (lf 8265096200508301541416) (lf 4362543145) (lf 4362543145)) (node (lf 1777817) (lf 1130511269750145062) (lf 1777817) (lf 1777817)) (node (lf 3178789) (lf 107763145932836) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 1098969576328527910) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 9371702673355143708688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15369543813) (lf 891797947497889800) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 107215269134371) (lf 15944059559947) (lf 15944059559947)) (node (lf 89464347826477860678582280) (lf 8264925054926368129048) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449747471) (lf 1130512367651176462) (lf 7449747471) (lf 7449747471)) (node (lf 17114718383) (lf 74773770403848) (lf 17114718383) (lf 17114718383))) (node (node (lf 44533509398537) (lf 774706001822973982) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384971431) (lf 8264898036627138740254) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 16845684774) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040449) (lf 6124994653782087483412) (lf 1040449) (lf 1040449))) (node (node (lf 118208171532423) (lf 963875884313002048) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 7896125292435443646508) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 138001057775664) (lf 1728715) (lf 1728715)) (node (lf 3522861) (lf 13153894448) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 134148204068912) (lf 4764917767)) (node (lf 3020234789) (lf 7896071233846752313360) (lf 3020234789) (lf 3020234789)) (node (lf 14564335813) (lf 1130484879725854732) (lf 14564335813) (lf 14564335813)) (node (lf 7449927751) (lf 129752774836328) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 963877532305375248) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745468587) (lf 9371954879332323426328) (lf 11745468587) (lf 11745468587)) (node (lf 15101206733) (lf 10403086356) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 114358941221000) (lf 1144021518340046878) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737416605737) (lf 8265006123018195828766) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068487) (lf 16846094424) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 6789140490831622602772) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846089) (lf 963886874261880899) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 9371864819434403758126) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 138005084799024) (lf 8523620447) (lf 8523620447)) (node (lf 3506485) (lf 108864805060676) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 135256305746036) (lf 1204357)) (node (lf 972878684850651272) (lf 7895891089861657165840) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047669808) (lf 9371909871923351961676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709958095056) (lf 936856485035114564) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9740061028098951421958) (lf 3506539) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127004935774343) (lf 9371648634557661675544) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928820162629) (lf 1130522263121756172) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 639585920856735752) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603766799) (lf 963853888912908312) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 7527046286976412385308) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 1130538756333289492) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7969669057857863204878) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 878297596391964716) (lf 86321931657363) (lf 86321931657363)) (node (lf 7986421783) (lf 8264925063722461151272) (lf 7986421783) (lf 7986421783)) (node (lf 14564384981) (lf 972867689868099620) (lf 14564384981) (lf 14564384981)) (node (lf 3375389) (lf 738672805482364950) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 1107975676205858852) (lf 2483101701)) (node (lf 121508719730837) (lf 7084261372214724771856) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 16845438984) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1130517868967493702) (lf 1925315) (lf 1925315))) (node (node (lf 11342585993) (lf 3473789) (lf 11342585993) (lf 11342585993)) (node (lf 57727112241161) (lf 8264898033328603856920) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629957) (lf 10403037198) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 134149546344456) (lf 15906480301) (lf 15906480301))) (node (node (lf 783713206245908614) (lf 954848888547205148) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61026184060967) (lf 9371864809538799108124) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330671253) (lf 1130517865746268182) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 747675606690611214) (lf 2056427) (lf 2056427))) (node (node (lf 47830836387863) (lf 1008901984982138926) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543129) (lf 9371954888128416448552) (lf 4362543129) (lf 4362543129)) (node (lf 679963) (lf 972868789379727398) (lf 679963) (lf 679963)) (node (lf 3326245) (lf 11006705700) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3473751) (lf 972868785957175334) (lf 13221666949)) (node (lf 855771350710796430) (lf 7822194185559232315408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 85221278810120) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1071971070926241872) (lf 16443613413) (lf 16443613413))) (node (node (lf 42332338626565) (lf 756694357259911184) (lf 42332338626565) (lf 42332338626565)) (node (lf 101716168319113) (lf 7896071238244798824472) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920488879407054918) (lf 1130522263255973902) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15973843152) (lf 7674674271766769500168) (lf 15973843152) (lf 15973843152))) (node (node (lf 10035389090457605750796) (lf 864780749256523806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403384938639) (lf 7527046288075924013086) (lf 131403384938639) (lf 131403384938639)) (node (lf 47834326425623) (lf 12349300792) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 91269397528596) (lf 3162371) (lf 3162371))) (node (node (lf 963853893275631750) (lf 1008911880586788928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564843) (lf 9371900847131911159852) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 138001997414448) (lf 1663131) (lf 1663131)) (node (lf 3457327) (lf 852016) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 972885278631592004) (lf 11208302727)) (node (lf 125905692598437) (lf 8265060158517142978576) (lf 125905692598437) (lf 125905692598437)) (node (lf 118761216065732) (lf 10403020812) (lf 118761216065732) (lf 118761216065732)) (node (lf 16577847527) (lf 138005084799080) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 1143993478645571600) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 7084261378811794538524) (lf 15772016811) (lf 15772016811)) (node (lf 15101206673) (lf 85222083657748) (lf 15101206673) (lf 15101206673)) (node (lf 7852679253) (lf 135249326424076) (lf 7852679253) (lf 7852679253))) (node (node (lf 10134659219) (lf 878297596123529256) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681343016) (lf 9371864810638310735902) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8191327264458147414166) (lf 16846258284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 828743699055116308) (lf 3326217) (lf 3326217))) (node (node (lf 10330573028832560971784) (lf 1144030866671910996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523358271) (lf 8265105211006091182126) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815)) (node (lf 3424567) (lf 135253084520516) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 7969741127546529169444) (lf 1204359)) (node (lf 221203) (lf 6198808649475800924176) (lf 221203) (lf 221203)) (node (lf 12953567420) (lf 9371954912317672259668) (lf 12953567420) (lf 12953567420)) (node (lf 843843) (lf 107762542248004) (lf 843843) (lf 843843))) (node (node (lf 9731907719) (lf 3342701) (lf 9731907719) (lf 9731907719)) (node (lf 1035920284480454790) (lf 7084261376612771282968) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386436) (lf 1130533258238197772) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 82472499068936) (lf 16040943787) (lf 16040943787))) (node (node (lf 81604190059559036492267526) (lf 1143997876692082712) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884109) (lf 7084333436405832597532) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135043605) (lf 747680004065943574) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896665) (lf 9529851918) (lf 16577896665) (lf 16577896665))) (node (node (lf 117108525703317) (lf 918841537910636588) (lf 117108525703317) (lf 117108525703317)) (node (lf 1396180759832100902) (lf 7896071247040891846696) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 14564384921) (lf 1071946881670430756) (lf 14564384921) (lf 14564384921)) (node (lf 3490077) (lf 972859988790083606) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 972867686445547556) (lf 4630618117)) (node (lf 990895282651873428) (lf 8264852992934283558928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940561512599404548) (lf 747682759421771784) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8929278100447367282850) (lf 138001997692998) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 31338833158153) (lf 7822194189957278826520) (lf 31338833158153) (lf 31338833158153)) (node (lf 8117504253868195217548) (lf 747682759824424974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 9002749773083725561864) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175854093) (lf 1008892084880695324) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770711055) (lf 9371909845535072895004) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002018649834406036) (lf 1130533258909286422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800687) (lf 882783596853985294) (lf 8523800687) (lf 8523800687))) (node (node (lf 5838659603) (lf 1144009971319988270) (lf 5838659603) (lf 5838659603)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 11140464678) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3211609) (lf 101162049536048) (lf 1006706695)) (node (lf 8191210140077751713934) (lf 7084333429808762830864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430036103) (lf 1071941932593037320) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 118757658525784) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932933) (lf 878296495001272336) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166412513416) (lf 7896125281440327368728) (lf 101166412513416) (lf 101166412513416)) (node (lf 1712209) (lf 1130533258372415502) (lf 1712209) (lf 1712209)) (node (lf 1949904) (lf 639588116121894924) (lf 1949904) (lf 1949904))) (node (node (lf 114908697059469) (lf 918841536971112478) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664260750) (lf 7084333437505344225310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 16845930564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3285391) (lf 114359142055956) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 1144019866924638272) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 7527136368864564609070) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 138003205521456) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 16509747248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 1026915284316102818) (lf 9371900831738748370960) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 118761216049288) (lf 1130494775330652172) (lf 118761216049288) (lf 118761216049288)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 711652308504789016) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 8264852999531353325596) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 1130511268542185492) (lf 5704933395) (lf 5704933395)) (node (lf 958549) (lf 6789149493632830849036) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 918841537642201128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133052920774802) (lf 9371909846634584522782) (lf 133052920774802) (lf 133052920774802)) (node (lf 9076798001593970114710) (lf 16509747227) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 7969930269934786052116) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462601) (lf 1144031966183538774) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228243487) (lf 7896125303430559924288) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 1130517868027969592) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 13959495760) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 134154915053656) (lf 90119)) (node (lf 119309428007061) (lf 5756068777307456864272) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341567) (lf 9371900858127027437632) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 1130534360702631992) (lf 17114587295) (lf 17114587295))) (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 6198808653873847435288) (lf 3154452519) (lf 3154452519)) (node (lf 13758980235) (lf 882790748511567884) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760168) (lf 76974940848136) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7527046280383705464964) (lf 878297595049787416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 7527028272577902870556) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 1130522263658627092) (lf 16309215443) (lf 16309215443)) (node (lf 8523800679) (lf 7969876222341210996748) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946361877) (lf 1008898681950724136) (lf 1946361877) (lf 1946361877)) (node (lf 169328549068820) (lf 7822194198753371848744) (lf 169328549068820) (lf 169328549068820)) (node (lf 53332287332377) (lf 1130494776941264932) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490065) (lf 114359276273686) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3293511) (lf 882795691481890852) (lf 1597579)) (node (lf 1269899) (lf 7822122127965194256400) (lf 1269899) (lf 1269899)) (node (lf 581699) (lf 1130480481410842632) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 1107970729880502284) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 9127198728) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 774708756574732316) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 7527136358968959959068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486509076) (lf 828744798566572054) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16510779576) (lf 9530310670) (lf 16510779576) (lf 16510779576))) (node (node (lf 954848893111279762) (lf 1144008874291871788) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 532537) (lf 8265060171711282511912) (lf 532537) (lf 532537)) (node (lf 14564368537) (lf 137999849750566) (lf 14564368537) (lf 14564368537)) (node (lf 3473695) (lf 91270471270436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 936839987327270950) (lf 10000343173)) (node (lf 52228882882575) (lf 7527028265980833103888) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758931077) (lf 1130504670667014152) (lf 13758931077) (lf 13758931077)) (node (lf 7047258149) (lf 1098987171132375110) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 57727649128457) (lf 7527055291976643887128) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436432455) (lf 882790748645785614) (lf 5436432455) (lf 5436432455)) (node (lf 16040943791) (lf 828737101985349640) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 1144021518205829148) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 7527028273677414498334) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106587207) (lf 11006148635) (lf 48934106587207) (lf 48934106587207)) (node (lf 1148555359906676926) (lf 7969930266636251168782) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 118208171548823) (lf 954868679756505152) (lf 118208171548823) (lf 118208171548823)) (node (lf 172627486654490) (lf 8265006130714777223212) (lf 172627486654490) (lf 172627486654490)) (node (lf 1827019) (lf 1107976778201088038) (lf 1827019) (lf 1827019)) (node (lf 3440941) (lf 134151559610406) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 108858631045168) (lf 2617368583)) (node (lf 1400995) (lf 9371729694952907980816) (lf 1400995) (lf 1400995)) (node (lf 14564335815) (lf 698136016963354636) (lf 14564335815) (lf 14564335815)) (node (lf 7986815079) (lf 1130537661385048152) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 918841536031588368) (lf 95117487743115) (lf 95117487743115)) (node (lf 7181017131) (lf 9371900836136794882072) (lf 7181017131) (lf 7181017131)) (node (lf 1513262256791060496) (lf 1130538755930636302) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16443662547) (lf 90169349013516) (lf 16443662547) (lf 16443662547))) (node (node (lf 936828446616682632) (lf 1008893184392585246) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622121) (lf 7527136360068471586846) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804250415255) (lf 16846028880) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 135249863294996) (lf 3482023) (lf 3482023))) (node (node (lf 31337759285257) (lf 1008918479804039244) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 7822338317239982850094) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 130852286480432) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 12348883000) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 16509747304) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 7084234350616960499728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1144019871287591070) (lf 8265096220299510841420) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457315920) (lf 891820488761327684) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79790579942186610048679940) (lf 3260777) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 7526974227183351070744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 936833944040112140) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 639585917098639368) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 918841536568459288) (lf 1171471) (lf 1171471)) (node (lf 11068532859376786292772) (lf 9371702679952213475356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 1071941933398343700) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 6124994650483552600078) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946329093) (lf 1144006672785104936) (lf 1946329093) (lf 1946329093)) (node (lf 1387172460662915092) (lf 7084333443002902364200) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 1549291054346960920) (lf 882795697320525860) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3408153) (lf 134150485868566) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3440973) (lf 1062939679261065252) (lf 1089541)) (node (lf 156132597514252) (lf 6198817656675055681552) (lf 156132597514252) (lf 156132597514252)) (node (lf 1630403) (lf 1130484879457419272) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1107993270875504708) (lf 1892547) (lf 1892547))) (node (node (lf 11342520453) (lf 3391869) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128487) (lf 7527028270378879615000) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 675618011243266062) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 118756383326216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 711647915559436422) (lf 864776894858919964) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189349391) (lf 7822338307344378200092) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307415701) (lf 891797948437413910) (lf 119311307415701) (lf 119311307415701)) (node (lf 16376332472) (lf 738668407435853838) (lf 16376332472) (lf 16376332472))) (node (node (lf 1237015) (lf 864786790463569966) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 9371900844932887904296) (lf 4362543129) (lf 4362543129)) (node (lf 778323) (lf 891803996086911014) (lf 778323) (lf 778323)) (node (lf 3195173) (lf 108862657576996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 7674674288259443916838) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 6420241635954756255760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 1130512367248523272) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1130522267685158992) (lf 7852564549) (lf 7852564549))) (node (node (lf 42332338626571) (lf 878285499884830736) (lf 42332338626571) (lf 42332338626571)) (node (lf 101716168335525) (lf 9371729699350954491928) (lf 101716168335525) (lf 101716168335525)) (node (lf 7449698375) (lf 936833944174329870) (lf 7449698375) (lf 7449698375)) (node (lf 140203773452463) (lf 1062924286098276360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10035244958226898321416) (lf 878296495940796446) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403384971407) (lf 9371702681051725103134) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106488855) (lf 393243) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523620417) (lf 675621311187435540) (lf 8523620417) (lf 8523620417))) (node (node (lf 711652314142883974) (lf 963875879145463872) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548443) (lf 8265060173910305767468) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 107762541953072) (lf 2056403) (lf 2056403)) (node (lf 3359023) (lf 13288128560) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 7969930289725995352120) (lf 4765048839)) (node (lf 2751766533) (lf 8265006115321614434320) (lf 2751766533) (lf 2751766533)) (node (lf 14027366537) (lf 698140415009931276) (lf 14027366537) (lf 14027366537)) (node (lf 7449927719) (lf 138004547862632) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 1008895936393117712) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234443) (lf 6198817663272125448220) (lf 11611234443) (lf 11611234443)) (node (lf 14027432081) (lf 738675560972320788) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 114358605185036) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 774711505823563816) (lf 1204243) (lf 1204243)) (node (lf 26941055115281) (lf 9371810767442782191646) (lf 26941055115281) (lf 26941055115281)) (node (lf 122609976533143) (lf 1269864) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 747678905225494548) (lf 3211529) (lf 3211529))) (node (node (lf 10330428896601853558792) (lf 1008922871206674499) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532543) (lf 7896161322331974303790) (lf 532543) (lf 532543)) (node (lf 6510338079) (lf 135250333057072) (lf 6510338079) (lf 6510338079)) (node (lf 3522869) (lf 114362363281476) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 747687701318516772) (lf 1335429)) (node (lf 1269787) (lf 8264825971336519286800) (lf 1269787) (lf 1269787)) (node (lf 106115624304824) (lf 9371954907919625748556) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958062288) (lf 1130517868833275972) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9740061028098951421956) (lf 3195245) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 783718705347707014) (lf 6198817661073102192664) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388872717) (lf 85221547245580) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 5534689829625983565832) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080514063) (lf 1008895936929988632) (lf 2080514063) (lf 2080514063)) (node (lf 103915460010125) (lf 7895981168451274506268) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610181) (lf 10403102742) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421719) (lf 675618016410648590) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117108257235091) (lf 864785697394393132) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228177943) (lf 9371729708147047514152) (lf 4228177943) (lf 4228177943)) (node (lf 119311441764505) (lf 90170356203556) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391773) (lf 738672809240461334) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 828752498369429540) (lf 4630585349)) (node (lf 121508719730829) (lf 7526983229984559317008) (lf 121508719730829) (lf 121508719730829)) (node (lf 46734412128261) (lf 738675560167014408) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 972886381565771846) (lf 1925283) (lf 1925283))) (node (node (lf 11342651529) (lf 3506557) (lf 11342651529) (lf 11342651529)) (node (lf 31339370061861) (lf 9371702677753190219800) (lf 31339370061861) (lf 31339370061861)) (node (lf 121509793800333) (lf 16845488142) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 135249057988616) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 954870333855924252) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 8265096193911231774748) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 1130522263792844822) (lf 134704470204565) (lf 134704470204565)) (node (lf 958573) (lf 6789149494732342476814) (lf 958573) (lf 958573))) (node (node (lf 1677910023) (lf 1008901980485607470) (lf 1677910023) (lf 1677910023)) (node (lf 3825541145) (lf 7084333445201925619756) (lf 3825541145) (lf 3825541145)) (node (lf 614427) (lf 91269867831334) (lf 614427) (lf 614427)) (node (lf 3162407) (lf 129753378816036) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 882806686598234160) (lf 13221798021)) (node (lf 999886538786652302) (lf 7895981161854204739600) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5839052807) (lf 137997836943368) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 1130534362313244752) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 878294295977984016) (lf 24740957921293) (lf 24740957921293)) (node (lf 101166412513444) (lf 8265006119719660945432) (lf 101166412513444) (lf 101166412513444)) (node (lf 12322848423588385046542) (lf 85221681463310) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1949932) (lf 7969930263337716285448) (lf 1949932) (lf 1949932))) (node (node (lf 10035389090457605750792) (lf 864777994370547742) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 855780147877691534) (lf 7895981169550786134046) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65427317907527) (lf 16845832248) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 9932505108) (lf 3187075) (lf 3187075))) (node (node (lf 963857191877664902) (lf 1008911876090257472) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564827) (lf 8265105209906579554348) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 114359611818032) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506479) (lf 15838576688) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 125905424130181) (lf 9371864802941729341456) (lf 125905424130181) (lf 125905424130181)) (node (lf 114362498449544) (lf 738675560435449868) (lf 114362498449544) (lf 114362498449544)) (node (lf 16040911047) (lf 135250333057128) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 1144021517400522768) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 7526983236581629083676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 137998641790996) (lf 1728595) (lf 1728595)) (node (lf 958579) (lf 738667307924226060) (lf 958579) (lf 958579))) (node (node (lf 12013707411) (lf 864783498371137576) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 8265096195010743402526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 15973179502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457291) (lf 972858889278455828) (lf 3457291) (lf 3457291))) (node (node (lf 84122774184073) (lf 1008923970718318659) (lf 84122774184073) (lf 84122774184073)) (node (lf 516143) (lf 9371909855430677545006) (lf 516143) (lf 516143)) (node (lf 1040479) (lf 891813891691561016) (lf 1040479) (lf 1040479)) (node (lf 3473719) (lf 118760544075846) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 747687705076613156) (lf 1335431)) (node (lf 221195) (lf 6346382602065745772560) (lf 221195) (lf 221195)) (node (lf 12953567416) (lf 9371954913417183887446) (lf 12953567416) (lf 12953567416)) (node (lf 106994141370981130044981282) (lf 138001863475268) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035923583015338118) (lf 7526983234382605828120) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 1071941932861472780) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023324234301610) (lf 675614714117668872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 1144021517937393688) (lf 87420906365067) (lf 87420906365067)) (node (lf 846771849111306380) (lf 7527055294175667142684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308436063486623812) (lf 747682760361295894) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577896633) (lf 101164599672846) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108257235077) (lf 1008900880973791267) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396180759832100886) (lf 8265006128515753967656) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 14564384921) (lf 1098968479434702884) (lf 14564384921) (lf 14564384921)) (node (lf 3522845) (lf 82470351798294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 1071946878650482724) (lf 2483200005)) (node (lf 990895282651873420) (lf 9371657637358869921808) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565910645915652) (lf 1130494775062216712) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 1062958374113345606) (lf 1876069) (lf 1876069))) (node (node (lf 80396297311661228071944203) (lf 3408255) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57728185999397) (lf 7895981166252251250712) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707800064226900869260) (lf 1130494775464869902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 747672308155727880) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361898509) (lf 1008895937198424092) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026049777679) (lf 9371954881531346681884) (lf 61026049777679) (lf 61026049777679)) (node (lf 9002984002601856041108) (lf 1071941933532561430) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884494345342271550) (lf 891790796242944014) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5838725143) (lf 1144021519413788718) (lf 5838725143) (lf 5838725143)) (node (lf 12416524441) (lf 9371729710346070769708) (lf 12416524441) (lf 12416524441)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635)) (node (lf 3375401) (lf 101166210285606) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1543577607) (lf 3227993) (lf 891820483057057840) (lf 1543577607)) (node (lf 303139) (lf 7527055287578597376016) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 1130534357481406472) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 138003205652568) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 783715955024183312) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166412497032) (lf 8265060162915189489688) (lf 101166412497032) (lf 101166412497032)) (node (lf 6510223437) (lf 1071941932995690510) (lf 6510223437) (lf 6510223437)) (node (lf 1933520) (lf 81373255860236) (lf 1933520) (lf 1933520))) (node (node (lf 114908697059465) (lf 954849988058832926) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 7822203200455068467230) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 13288128539) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 118757188632596) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 1144021520621748288) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 7822284274044454305838) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 10402725936) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 107764488110136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 8265105194513416765456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 630859) (lf 85221546786828) (lf 630859) (lf 630859)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 756694357796782104) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416811) (lf 9371657643955939688476) (lf 59926672416811) (lf 59926672416811)) (node (lf 7718232147) (lf 891797948303196180) (lf 7718232147) (lf 7718232147)) (node (lf 16443662549) (lf 828739301008605196) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 954855490918711336) (lf 1220629) (lf 1220629)) (node (lf 3825508373) (lf 9371954882630858309662) (lf 3825508373) (lf 3825508373)) (node (lf 1777753) (lf 16510050422) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 90170020102166) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507017) (lf 1144037459110920227) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341871) (lf 8265060184905422045248) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 1130522266074546232) (lf 17114603743) (lf 17114603743)) (node (lf 3440955) (lf 129756331606096) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 135254426697816) (lf 155655)) (node (lf 119309428007049) (lf 5829855753602429288464) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819226783) (lf 8265105220901695832128) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 1130537659237564472) (lf 1843297) (lf 1843297))) (node (node (lf 13745036271623) (lf 3178857) (lf 13745036271623) (lf 13745036271623)) (node (lf 2751782919) (lf 6346382606463792283672) (lf 2751782919) (lf 2751782919)) (node (lf 15772246155) (lf 1130511268005314572) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059760168) (lf 6789032397843495747592) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 7527046286980976582794) (lf 864780748853870616) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926672416781) (lf 7822176177757792567324) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 85222084116500) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 81373390077966) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 1008913530189774888) (lf 46731190542357) (lf 46731190542357)) (node (lf 169332575764516) (lf 7895981175048344272936) (lf 169332575764516) (lf 169332575764516)) (node (lf 1549291054346977364) (lf 90163174998043) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3522833) (lf 118757322850326) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3342663) (lf 891802890870849572) (lf 1335443)) (node (lf 1286173) (lf 7895909104260166680592) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 698136016694919176) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1098986071620747332) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 57727112241189) (lf 6346436649659320827928) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 1130538755796418572) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 101164197019656) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96217938911371) (lf 878296495806578716) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763625100) (lf 7896071240443822080028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470319301) (lf 1130504671606538262) (lf 134704470319301) (lf 134704470319301)) (node (lf 135256306548920) (lf 129751902421006) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 954846693886673028) (lf 1144008871808360492) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 466985) (lf 9371864816135868874792) (lf 466985) (lf 466985)) (node (lf 1843417) (lf 1130504672680280102) (lf 1843417) (lf 1843417)) (node (lf 3490079) (lf 11006246948) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 972868784883105830) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 7895963147455695224848) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15369674949) (lf 882790748243132424) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 1130537660177088582) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3244417) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 7822203197156533583896) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449747527) (lf 1130511268139532302) (lf 7449747527) (lf 7449747527)) (node (lf 17114718439) (lf 936823494652854280) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361882121) (lf 878294296917508126) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122137102) (lf 7822176178857304195102) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426915254355) (lf 11007123492) (lf 65426915254355) (lf 65426915254355)) (node (lf 9408965512754617893054) (lf 972855591817641998) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118207768879239) (lf 954870336271843392) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 9371810775139363586092) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415)) (node (lf 3457325) (lf 135251071254566) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 114356189265968) (lf 4764852231)) (node (lf 1466531) (lf 7527136352371890192400) (lf 1466531) (lf 1466531)) (node (lf 14027382921) (lf 1130481581190922252) (lf 14027382921) (lf 14027382921)) (node (lf 7047274567) (lf 1108004263508508699) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 954842291477438480) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154468875) (lf 8265105198911463276568) (lf 3154468875) (lf 3154468875)) (node (lf 1712333) (lf 698140415546802196) (lf 1712333) (lf 1712333)) (node (lf 16443662515) (lf 9395634188) (lf 16443662515) (lf 16443662515))) (node (node (lf 114358941237388) (lf 1008913529518686238) (lf 114358941237388) (lf 114358941237388)) (node (lf 26941189333009) (lf 7822284265248361283614) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 14496235547) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 6125057704176870785044) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 1144026463994478659) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 7896125293534955274286) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 138004682096688) (lf 6510338135) (lf 6510338135)) (node (lf 3424565) (lf 129754720993336) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 135255768875116) (lf 1106053)) (node (lf 7969822186296669536392) (lf 7526956208386795044880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 9371900864724097204300) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 1130512371275055172) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218610196615) (lf 7895909108658213191704) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710789) (lf 1130517865075179532) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 6789041405042750504968) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204107) (lf 954846689523949592) (lf 17043571204107) (lf 17043571204107)) (node (lf 11068532859376786292748) (lf 6420241642551826022428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972369477) (lf 1130534358286712852) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114783975) (lf 675618012652552206) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704491029) (lf 1144021519011135528) (lf 5704491029) (lf 5704491029)) (node (lf 3825524759) (lf 7527055300772736909352) (lf 3825524759) (lf 3825524759)) (node (lf 123709622509781) (lf 891802896575283236) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424537) (lf 135249997512726) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3457357) (lf 1071946878650023972) (lf 872488965)) (node (lf 103914386137229) (lf 6346391609265000529936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 1130485978969063432) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1130538759554515012) (lf 1892515) (lf 1892515))) (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 7822176175558769311768) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 698140415144149006) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 9127657480) (lf 15906676941) (lf 15906676941))) (node (node (lf 783705509597364358) (lf 878307490923020316) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026184060971) (lf 7896125283639350624284) (lf 61026184060971) (lf 61026184060971)) (node (lf 134704738771093) (lf 1130512368188047382) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089211) (lf 6789140487533087719438) (lf 2089211) (lf 2089211))) (node (node (lf 1677910035) (lf 878307492130979886) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 8265105207707556298792) (lf 3825541145) (lf 3825541145)) (node (lf 778267) (lf 1130512369261789222) (lf 778267) (lf 778267)) (node (lf 3227941) (lf 114360215797796) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 828753597881057318) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 7084324422609508073488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747289221) (lf 1130517864806744072) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 114359612014672) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932939) (lf 878287698908119056) (lf 42333143932939) (lf 42333143932939)) (node (lf 92919941079177) (lf 7527136356769936703512) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862215) (lf 1130517865209397262) (lf 7449862215) (lf 7449862215)) (node (lf 1144045712696983726) (lf 1098953083654111240) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10035389073414974177288) (lf 783715955963707422) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015105872015) (lf 6420241643651337650206) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426915254295) (lf 1269808) (lf 65426915254295) (lf 65426915254295)) (node (lf 794689) (lf 9002686729286012026900) (lf 794689) (lf 794689))) (node (node (lf 7895918115861830975622) (lf 963877535526600768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 9371864818334892130348) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 138001863180336) (lf 1728667) (lf 1728667)) (node (lf 3408175) (lf 13959299120) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 936849884542795832) (lf 9597689991)) (node (lf 88255274378863047984037892) (lf 9371810759746200797200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564237449) (lf 1130485979237498892) (lf 14564237449) (lf 14564237449)) (node (lf 7986798663) (lf 130852286480488) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 1008885487811190800) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772000427) (lf 6346391615862070296604) (lf 15772000427) (lf 15772000427)) (node (lf 1843409) (lf 747682760227078164) (lf 1843409) (lf 1843409)) (node (lf 9224480056519836713138) (lf 118756651761676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 878296496611885096) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605713) (lf 7896125284738862252062) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804116066455) (lf 2056296) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 6789149498030877360148) (lf 3227913) (lf 3227913))) (node (node (lf 10330573028832560988180) (lf 1008922877850550356) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592303) (lf 8265096203806836424750) (lf 4362592303) (lf 4362592303)) (node (lf 778327) (lf 138005219033136) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 118760409858116) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 6789149506826970382372) (lf 1597573)) (node (lf 237595) (lf 9371630615761105649680) (lf 237595) (lf 237595)) (node (lf 106115624304824) (lf 8265105231896812109908) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709823844560) (lf 972885277557686299) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 84122371432583) (lf 3244397) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035923583082487970) (lf 6346391613663047041048) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 59928820162573) (lf 137998105378828) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 81372987424776) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 1008889885857701912) (lf 3154255887) (lf 3154255887)) (node (lf 130304812884133) (lf 8264916049926136627228) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933972254741) (lf 16845553686) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 90169483231246) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117108525670547) (lf 864785690951942188) (lf 117108525670547) (lf 117108525670547)) (node (lf 7986274327) (lf 7527136365566029725736) (lf 7986274327) (lf 7986274327)) (node (lf 15101272279) (lf 1062939682415673380) (lf 15101272279) (lf 15101272279)) (node (lf 3440925) (lf 747680004737122326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 8781478931584518651940) (lf 1409392645)) (node (lf 846763051944411276) (lf 7822131135164449013776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940565911115702338) (lf 1130493675550572552) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990851) (lf 1130522267014070342) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 7084324427007554584600) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 738675560569667598) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 738665108900970504) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187857) (lf 963856087936163868) (lf 1187857) (lf 1187857)) (node (lf 25841409253391) (lf 9371900838335818137628) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406084) (lf 85222218334230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25502318700) (lf 747675610448707598) (lf 25502318700) (lf 25502318700))) (node (node (lf 5838675991) (lf 1008913530592428078) (lf 5838675991) (lf 5838675991)) (node (lf 106115288604825) (lf 7527055302971760164908) (lf 106115288604825) (lf 106115288604825)) (node (lf 1558297153620230170) (lf 137999850209318) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3211559) (lf 134151425392676) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 936849882931986480) (lf 7231862348606289805445)) (node (lf 999903581552459926) (lf 8264916043329066860560) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736550504384708614) (lf 1062934733338279944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 1130537660848177232) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 774708755769425936) (lf 42333143965709) (lf 42333143965709)) (node (lf 92919873962120) (lf 9371810764144247308312) (lf 92919873962120) (lf 92919873962120)) (node (lf 12322920488879407054862) (lf 137998239596558) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15973843152) (lf 972852293282758664) (lf 15973843152) (lf 15973843152))) (node (node (lf 10035389090457605734408) (lf 878307491057238046) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071961176664260774) (lf 8264916051025648255006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 13153894427) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1008913531800387648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 9371909854331165917228) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 138002668585008) (lf 15101305045) (lf 15101305045)) (node (lf 3522863) (lf 15972810800) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 125905692565637) (lf 7896161305839299887120) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760544960648) (lf 1130493675819008012) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911015) (lf 138005219033192) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 702645109250031640) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 7822131141761518780444) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1130504671472320532) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 7969732107153134878732) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013723795) (lf 878307491728326696) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 9371900839435329765406) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076770979996205891734) (lf 16846274670) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 1098959680723877908) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462613) (lf 1144031961552699427) (lf 101715094462613) (lf 101715094462613)) (node (lf 516127) (lf 9371954891426951331886) (lf 516127) (lf 516127)) (node (lf 778271) (lf 1130512370469748792) (lf 778271) (lf 778271)) (node (lf 3506487) (lf 13288407110) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 8781397866791225835556) (lf 1597575)) (node (lf 1286299) (lf 6420169578360718196752) (lf 1286299) (lf 1286299)) (node (lf 12953551032) (lf 137998641618964) (lf 12953551032) (lf 12953551032)) (node (lf 1892581) (lf 1062957274601717828) (lf 1892581) (lf 1892581))) (node (node (lf 10268778631) (lf 3482023) (lf 10268778631) (lf 10268778631)) (node (lf 1384489) (lf 7822131139562495524888) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 1130534357749841932) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 7674521149379438624776) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 711654507528044572) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763674276) (lf 7895990175650529263644) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544182333624451366932) (lf 1130494776001740822) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577667257) (lf 107761669537806) (lf 16577667257) (lf 16577667257))) (node (node (lf 117108525670533) (lf 1008900885470511148) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396180759429300246) (lf 9371810772940340330536) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 15101272277) (lf 1107975678689460260) (lf 15101272277) (lf 15101272277)) (node (lf 3359007) (lf 7305739397988488773654) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 9076870031144286797860) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 6346436645261274316816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 85221278351368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1130533262130511942) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 57727112224777) (lf 8264916047727113371672) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132620) (lf 85221681004558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 7674593206973476683784) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854089) (lf 1008892084880957468) (lf 26939175854089) (lf 26939175854089)) (node (lf 91276186993368266130636814) (lf 6346436652957855711262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002017000365523092) (lf 1130534358420930582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678942) (lf 972855590743572494) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 87421443301523) (lf 918839882200670272) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532782744) (lf 7527136367765052981292) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 3408169) (lf 114360350015526) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 972885277557686320) (lf 2617319431)) (node (lf 319523) (lf 7822203192758487072784) (lf 319523) (lf 319523)) (node (lf 14027382981) (lf 1098963530357309448) (lf 14027382981) (lf 14027382981)) (node (lf 1099008066820014244) (lf 1130533263338471512) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 80999653353768227677749252) (lf 864780748316999696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 9371864807339775852568) (lf 1400875) (lf 1400875)) (node (lf 5436448785) (lf 1130534357884059662) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 82472767504396) (lf 7986913395) (lf 7986913395))) (node (node (lf 114908697043081) (lf 963857187447791646) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189365801) (lf 7895990176750040891422) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038389123694614) (lf 13288824902) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326211) (lf 9932963860) (lf 3326211) (lf 3326211))) (node (node (lf 31337759301641) (lf 954875276826345539) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 7896071250339426730030) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 16845176880) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 108863999754296) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 1026913085091496068) (lf 9371909838938003128336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7181279307) (lf 137998104920076) (lf 7181279307) (lf 7181279307)) (node (lf 1108016365720617126) (lf 1130537662861443182) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552966797) (lf 878294296514854936) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403964965) (lf 6346436651858344083484) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430150867) (lf 1130512368053829652) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 891789696731316236) (lf 16443547861) (lf 16443547861))) (node (node (lf 15944596496403) (lf 963862690173468712) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852204069) (lf 6420241649148895789096) (lf 7852204069) (lf 7852204069)) (node (lf 53332287348821) (lf 16846340214) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375377) (lf 10066722838) (lf 3375377) (lf 3375377))) (node (node (lf 119309428007063) (lf 1144037461594194016) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341855) (lf 9371864829330008408128) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 138001058168888) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 135253889826896) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p40648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa328e1c32902694706212866f0a96115a8dfc8870d0946f620591bb8c0a095a3ddc8910f7546e686b8820a36f21bc3dc51b5904a46be8d78680a36719cc38c91b18c621b3a8d7c86f111d46b68988886a3570ccc14645798846193428a843c8aef15dc2e18578a35316548d3c4ff0ae9469637186590c75468e28b843c912320144488682a34319bc2ab8456a33f45fc030888f01221dc64378770a33b010c0ac916ea3371d0c36751998026003c0e6519784be0abc14691490121465638881d0a327175c2fd860ea1ab020486a5191838a180c2ba48a18336177c29d47098c3a1c2444088a91141463e3a7874b1765463602180b7003204120eac1d51eae079c7f141d583ca07ac7ae41d183aa006c0e8518b84c2013413c518982e606828c3c4ef230b169c30a5183804203ac84e518191661f1e44f87c68f97204c3e5517f8cce1a1a8bec2e1068945ee32e8280a2f302fc0804259879a0f1c2ff8258853b101c14e517782e6073a8bac82b115e20da8b9c805112109be12e8039061209ba8b8c173034d1d86343825d061200e43b0516f817e0412852c221214a17528b6c19722c145ae131867b053945a620090e6864b04bc17680bf0649231621585d70bb2114230bc3b90839185630b85b90c29200e46283c51026200a8b3c39d22cb22fc3f9c8a50fe5458e215865908a2177c29a907aa2c3177c83d423d843e08f28afc3b90829457605f8102a2b7089410f8102a2b314043775157817e04b28aac26505da00aa8a9c3b7034145462008414a29f007431d514d884a01b422b514b84c619dc31d514990fe1daa8a3c08f0f5b1eb48a2c8a90ed9450e44587dd91461f728a0c685227f0a3489ec87f110d1f6645387d8a277207c453876aa273006c010812ca26f0bac1aa5135916221164528844a26718ec39886e90ba910ee211843aa263229c40f512fa25e44c47e082a11f6544c615c82ad1f4944be7d38fd3054e3eea896c25d04dd1b9639886e4a257108c321843a8dcb1b942ea51298c861a1a893d127029204ec79051279db2050c776512582e6068a891c47d093944860e2860304b5042e302840b0e89041e08380110215447e2718152a23b177422084baa23708641fb81b10495445610c83fb02320932872c4e70db9430e202872f0e161d0a12bc22104ad42f620287449faf15740d5c7630f4506960d280130355107e13080470cb60b4c13f441d883e0f1c20e47598042006c301812c8eaf00343ac87568f1f1a64244408980fe0222298c87508bb22943c7400b801600048614089885a15bc33c845c810f10243a3400780c205140038fcc801319141374007828a01747bf8007028a017c02d80591e363eec7eb835321b9001e0a281471f9e10b40a28089010e017c03080591f76098c33e846508ba3f4c7e8854308be3f2c00490bd000e3e9c24c8f551faa014432b827f222a4392293c5270a62175288cc6630d11217e45388868eb71d6c42f8588a203087c880511782e6074a3a3c72f0e8d445633e842d028a022402d80591e360d4c22e8fd71fa611942b780091f4e0b3439551138856098402a802aa22314342c4510fa2121a1a886c2eb0639442e66f8cdd0ba944268838888832321bc40d40078a2e001c0008190a20f22a43d6510582ea0f823d9c1730f1301440d340098cc6190c0048001217a1a1c06c8761912209bc21cc7610f65031e11280c68323162421c885b1152035c3c48190a1871624861843ca207227442f51018baa0f3c11f50ff8cea19f41ab50fda16e32fa876c27100551e7e876879ea1f7135484cc7650f4920e684c8838a1f31cbc14e86770cf61d1a87bc67b053543d6131829ca1e705dc0e650f182e60732877c3e7047543b645d8870a1d7067c0cb802aa1d306540ce802aa1cf0bac1ad50e59f9a43747dd423b8bbe08ea871c5dd0a714386216845ca1bf10b433e845ca197087c86550dd84c619f414e50db87ca106a86cc8190ef3228c3bc50bd8cc642f2864c5ab20f1225e10f90c8906b22ec41a47ed9146225a3b4c7690fd9231e45188c6a1af22a440b50d58cfa0a6a869c00b00021924353843b112e228c40c484d91762132868c78510e51d963b28838a19f43342af485590f621523b1c76310a1433642a887b0fed432e2f090c987ca08f2863c81b10de1ec2862c3e3215510e6005800108721624861c8171152216a842c5e1210943063f388a50f2d42fe1dc872a8e831cbc3a050bd80160004321843b21771a1c85cc8171152222285bc221044a04b285ac7e7114a22c2859c2eb06ad42c6139831ea15f420c45a50ad84ca099c1f050ab85d60c8a854c3ed0739429e3b2878302a51e564048785915e1e523b3c7670f0942960bc8256a1470e24850c8090fcb22bc3f2509f89ee157284ec1a70471426e1428fba90ff229c3da413382263c6a098c131003204ca408c76910211f5e3b487d68eab1d5443f861ca133227c4605097868a425646087d3913e1f4a3e6c8bb0f99424e0b9802aa123088412c508f89fe14ea456c8af11594236403908b91761e7a844c8c30f4f21ec3d348b9917622e2843c61d110e229c43f5085843e03fc1f3823ca1071d9c3cd5081842e0354116907f82a641f63ca88af0f0108ee10f819b047541ee10f823a8457085c1155079816a084a83bc483097141d634e83db0ba9) (ReplayFast.packedGroup 6 0xbdc8ce52538c8a1a1a925c041087a14340d3513f8cd244fa91dc66905660a32261c05f056647d225ec4bd0b7a130a912d19723e700840e951978ce201b443f91b7051945de1a990df8cee43d286cc173244a45da45dc353117540f68c990d4a073222486b84df225540de3219036a05f01ac8f9458d8b1a3c5a813c7fd10e50bce179863a8b1b48ec2c64fad8a6a11422c6cfad0b1a01cc86f501f8806106a2c6cf172476163280cc649017200ec18380e121b210ea2c6cfaf0b1a406403a901ea04b14dc0d3458d8b1a40e423491968b1b40947d7919700ea118c813857d1f6616349255027899640f487082ad0cea40ba812c8c91f5e409c03a9024a32f465c8135039a05240ec345c2ad0d15409e813868b20714946249912a8b1747042a5858aa49f18fc8da524d879608f281fc63f0d0140de40d90d4a06719d487050258996438433c8675207e0e4481b458d8cd21a2c814902522520e5c446903322061c7481885150c1616340db8586a27f44fc87c524b8d1640a492590248d171a2c87c524b8cd244a4905888710fe43e47c991cb1ed1492686b924791121a22922c40b24871814848501f8996438433a901ea483221c8bf523f911e1a22345c87f0d1540f626590e10cea40f291ec6410d0d435601d90d4a47713247d752398c9a10f291bc1b708ad48d6814854f206548ce321885ea4630cc4146522f87ca41ea81ac40304a5405e8d686888b17208c881858a9193232481a9017055a408a916c5e1047148a62ee92138a72481e2e584ba8d17221c344c68b0c321a228f7c5ff04a946be4438680a34b181412d51a1890a031a6c8cd8f1b2217528cbd03920320ab48135193a17244a289fd13d2251448e8948643007e222486b843ca1f3019419886690519435624a912aa1531cb4371872aa13b038c01550758bfe424280ec5db04712326464902b05524072464c2b10586405245dc677053122be321917e915301f491448a780be465a452c21f2139217e334885e914718fc909489f8cd244fa44ec669235d224e1109206910b098c87c48838e6641d243dc05b23dd21e602f90d490df10ac8d2486d884a4682004c25d001121ae26e9122848f0864123424d84320932116c217045908a610b8228886f108c21b443f884610fa409c3a52151093e10c824e8497086412542498432092222bc42508ad0a3612f828c8f53204c3d4479d90261e723c8c8130f211e1e40987868fff21ec3ff484990f621e241dc87b109120c643d883a900b21ec418475f900a1d7a3f0c8050fc11dce40287728ebb21bc3ae486190de2182412c86f10491dee437877a817b227c05e482f913e20ba3e0c89f0f811e0e44f87828fcf22943f347fd915e1ff23a9c8af0ea520ae457882a900322ec40047ef91761fba434c89d119120fe451883e8eef22a43bb400d914e0032348c8930d211876442861c90cf220c30e45b790da16da432c8670b6d218e43485b69003218c2db47ff90d616da3fec8650b6d0f1640083c48ff71ff41e247758ffe0f123a9c7fb078902f63ba80bc801b1d4c006475d8eba00323afc75f00191f6610f87d88b1f163c8c9429d84c60a728bdc26122f54566398915884df192c1375121844244823c7c42f0f1d44562fb9114a17b1cbc85e417b844605ea377c7310ddd0bd613282f48e7f1cbc39f47438e5e1d0a3a2c72f0e890a661318298852f098c14b4489885e122211bc21f046d08e610f8238847f087c11f428184c20a0213fc26104fd09ee130827a84fb098413e429584c60a52228c42b08a11a76399869c86f7099c1bd450b8862142a13cc26104f10956110825484b7088412d42538442094a915c07d21ed042e397810aa1bb020486e522984c607440928294a44f06fc0155225823a00aa911c6e30e310c9e321881b243d0c8619083cb064d488603a90e0a43b16dc1e2921d10d5487e01f91a2a2830684010810090bf0ab48a0481f8cce207c42f917e8f371e6c1e2921d90f6200290dc2d1243301cc14dc2630cee0a6a90bc8730c19485603982d121ed484e1618684903f109440f84570a86074a89fc2ad04be4464199913ea35f0ab4344514184be0ccc8a0481ba35e206a908c1d3241f0084097520d8c821a02905c03f225242e48d148518b6e21442ae5209816e0044097520784c60a7412952058eae2082901c2630cf60a5a8c1c5e1230543de13190f6a40321cc421c8af1085468e2118643234547fe3ca8412a3e710948f951fd80fe437a8fdc08121bd10f6211843ca3f304e404751f780fa45aa8fac03103ce02428f9c54d08ad46ae12f91aaa3e316dc428c851114a219a8f7c66921a947b606085d4a3d701ec87051e98c86479e3318684a3cb051404751e38c8245fa8f0d0b922fd22464488772a2e745cc3b951dfa292023244ac8a911291df6453877ca3ab0c1c324849923a947763da8374a3b7008409a51d98bfa184a3fcc8bb0ff20f128e2c4050835435612f82ab2389150613190d48a7b14f42dd85408fb3177c11c47b58fb21ed28ebc3cb06a9475634686a6a3a718b4317802aa36f0ca409744b5a36e2092253c4b5094e175240bc8a9102e15e28e8c70b0c75473e03091c0910322a4440861c812b098c14d40938126000404a51cd884600d421e51cb83ee445a8e4c7850f4145168a28816a38f00d42bc51c58662)) (q (ReplayFast.packedGroup 6 0x9f2a02c2250446444c642866304c65004015842d0c4a322413e84d1059e1a146328c23111e00d40308771011e500e09b90b6a80308941119113190a00b40238051184631a489186850a36223c65087710cb64ffc0f28c81059a09ea9ffc2250442024c92b8137025a31929fec42d1912134463293fb89e242da9fcc1b304911d6e2a5875b23814fde0cd83bea7eb037411653f385ae098401582750c754fc635486af0c754c5e26e80dd045a4c5c43353ef8caa194c29b53ed8fe6202a9f5c7330d3217529f4c26504c60d529f3c5df018a02fc2ea83cf04794f960e481cb00554f8e178835aa7c30db40458156a7bf179c2f58c08a7bb180c0e28254a7b713549ecc76510a54f5e30181c504ad4f563c3887ca7a7116423953d18b9617142ba53cf8b2a4eca9e6c0d504594f2e2f585ed16d94f2630f86290d6e1b5a9e3c6fb0e6e44d49e153c5813205a22cbc5fb0b2e183a9e1c4f70b021482987d30f26f54ede1b093b6a6af0f2c1e3828f26ad4f06057816aa77f196c14053bd8e221caa9ddc40906bb1c44300874286b30d741e98358a773066c3ec53b785c20c3a9dac4f710014ebe36593aea767066c29c53b1838e08429d7c4090e894eb63608344a7570b7c41e53a981ea08e29d3c82f0f494e963f787e2a12f1b0484b873ca7471bec1c453a18326141c0bd539f87764b32844c5f907fe1c1c844539d80f20a522fec5fd0c214e6e3f38386a733195c13e5397868a1f5c26b531da63a1bec3ce88b726f54e56374850aa7270be41c2539180fa43c29c7d1650e7942260de873d2112093a186c7f90f860c329c6d38506894e2e03e8294a713195c13d53878ea61fc41cc53858f4e1f529c1c285067d42d685a8386a70313ac2ec91d8a6ff0f948b0537d81ea432a2d9c3890fc61fac3fc883b0b6614829bdc6a50e6d4de632d8728a6ef02bc9bac3bd05b94dce0be851e90cf11f424f45ad8b5a14823aec75d10cd4dc635886ab0c754dbe1f380f3046e064c0cc8097015e45549a8536d88a615c2072c0ef01c94d0e2d4934281cb0394015536b89e605aa9b4c7ff11694d9e3b4884aa19b43341ce536581ee05aa9b1c47d09354d863f987a2a6bf19dc14b535d8d9610241ab807906b54d4e1f39352a6b7140c0bd5359854a41229abc12306a94d563ce884aa6a7176c985535181e608dc191831d03324d3299bc5f7266d4d3e18e934d8cae09fa9a5c3e326454d2627f8572a68f0a141cd534581e608da9a1c4f30c294d0623e84d6a67f0eec20e533d80de04d299dc34726731f4c3fa53378232093a99ad09909ad1dd6142877526671f4c1a048038e0e200a98dc40726354cc637d818f07121fac3f39083116208a439b932f81924cb634f8322a65706141155329a16a0e22993c0c904514c96422851c9007200c39e53238802106a990c40106b54c7e10c87f8a63b03742ebc18f0451167e2cf85d6a637049483a45d78bae184241ec28306ad1f5e3eb883ca6334c240f65317905e1e6242ac85511854c5640288b4a627196c13d531189121752987c8b3105e127a986c43309354c2e079823ca6131e143c6530780a209e2982c76509a94c0e13d82790c3e003c14c53018bb608f288fc0d902260d8c126911f25ff1e0c3d2513b80be19c4048913b08ad49ee328927aa5fb282c08c8a06a5f7011c13e52f9856a49ea92bc05b027e0232240c17303f2012c92b4395809606a410f82310ba902f612e84250eda1dac8839131225a115c17c839503761dd43ab84810179424e03b9092a5ef052c04952f582e6444a979c67105194bc693d8145228d4bbe05f816aa5db0a0407f81a4a5d701e48bb51db80ee476c0eb52e9806605148a392b4a5cf02440038092a5cb0d14971c7d30ee94b863349252a5bf023c3b8888f22fd4b7601891f5228a468a91cc51b24714b6e01a919ea5b3223c34252d780be097c01a87570902135c96ac76510c522ee03c88baa5a71f8c1c452d18cd21a1a967c66922514b361f28414867700cc02d876d0ed6441c43f800910f648ec19b833b25971fe43e1830ea59300c493652c78ac64382925c65124954b163019090a58701340b252c182d2041a95fc6e706f54af603e8094a577014493a52b98ada438295bc02f25594ad6322927aa567197402a8450a56303043c752afa54e024a956d2a7011d4aae33380330d37191494d42f58d360bd2954c03501214a9e3b8923ea54b1914331910f24f54a8e32291e6a54322448fcc02f00b647e294fc2cd0a814a760178663028e4a6e448808ea5331dc44479118a52f07ac04952958c8610f421d84f72527127c4178862a5230c0c1ba51ab8cda46aa947c66d10f14a36328843aa50b19b4017813925091a76241869ca51701dc8cb52898a2e499a943c66d00be0504942c33d2507023c940d149051949fe33e8298a17742ec21d527d80de056405f9196a4f700e4181912ca4f3148493bc84510c949d632d827ea4e74424344514386ea450c34452718b7215d2937c5c30c1d49b628b843ca4d70ae493352698cd24952933c651225a431c21e5265a21e0022931c65d04fd49861e98322a4bf197413e5205a05e15343adc75b104500de0b780b9006e481292ec07103f602da902c425240a40ba92dc04704f14966322910ea4af14bc0d3525580821914342888921ae441c21d912d0916) (q (ReplayFast.packedGroup 6 0x308c6348649092231e414c8661192a0b14a004491855612423dac22504420c1c3da8499176e24a409a942092532edc2e483d5053219ec3a386c1179d1ed61838c47028a1ed46d482990cfa383470d80610c7e0b1494e8a3f09e2384a3dac33305562dfa335c051008e08941119113005a0a7c33583071252311c67c8145129236a4199866d00be0dd43da828c92930a7c112822322260b346f88e1b03ca198c451917325cd24a624c8649124f475444c8191087519ae14f8051008e08941119113190a308c6348649092231e464a8663280112461128221066619b402f828d0f6e435c9648c91026a319426884cb1912119464640db879a0f6c19185d304461704112849101b6098413491132826505401584c1124e19ac183940f281a3252335c42d0b82174c26083db043e0f5464c8e791c3e38f433583571b720ccc4d880dd125119ae335803b053e0b3c62b8e6b028a0184a0d49279ae20f341ed83230b82174c112822301b6444c260826100565054134849107aa503c1ab894c81b712441e683db0646088c1ea82251292509ca03899919b20d5c131802b01b6249c9fe8c94924f10ac24c8d5881b7501c10f89271932365c06b80db282d3366a038223044a0884a04942d129a39e46cb8333066a00e46dc8cd904c604ac0158137282d2536a048225044204d411182252842098c015842b129950b6a0482250442327419a813518c9501ea1694071931509e4a48491079a0f6c19185d304460f542e08225098210ac015826306ae3784a109409285a509c64c542d86060c1c6cb5421a8420cd41988dbca843174c2e485c10b9e32ec199910a9bc308941108134929312441e683db0646174c11183d50b8208941108de118fa37946c4942d06121304215802b04c60d5c6d19409067a04d465f4491879a0f6c19185d30446170411282210922378463e94151b120c24a1684c1085600ac13189491b4650bc14f942104de37443d5867100da21fc1468329026a046465f542f84c6368c4b682a71bb950b66c48309044608944cc8497093237546e6842b0056098c6d1846d187e0b5c152896ca82b31f46f083cd07b60c8c2e98223043e170411282612226504c01584c11b9a0a7c21684990c9200ec6e8899b12620354472843b0166207461f87732829509e63c8c6518ea0cc41829408a827088c112942ca7e731e41568c94892312441e683db0646504c111822527e60c141838c7504c2444c015842d0c4a322413e829f284e32342648c65216e50ae0598474a84f0c1c2168c89044a088c1828c75222632142e085d3098231e41ed83d5284e0d5463283310d4a26c2a13c06d0ce2507c6118035250708941108135216e0ca409b9282a84b452404753f389220f341ed83232826174c11185c1044a4fcc2609425133250a4a15941f053e509ca16c27d04c21894015542b879a0f6c191941309224fcc2e085d3098250941118225124a50ac130802b0c4a0a02a15c223044a50ac01582d712dd50ae16b896c9333088c1128999133600aaa14d429092e124c6425429991a12647094925a83e2492a12c3db04460f54112822106aa50244a6802b129250944cc494d8442266c4a694258232331424c8c64924b088c10f8225124a00ac4cd892712de02cca1488da924b087c4928999285625b29f9c3cd07b60c8ca0985d30446087c2e082250856444c0158925284a12fc4cc942312da4fcca15c0b311ae50a626f80d719194fce4b686350c5e18e4111822527e5509ea1382a1056e30eaa13cd83055630d2a12c46d05ae25b4a11d42305720ab46c154239b2a0a846da541f82ba42da248c3cd07b60c8ca098223044a32646dc8491005609846cb8303054225b4a0f8e1f04c232641e683db0646174c2e09423133212fc23682d6a847087c49286350c5e18e4111822501ae235c05993f2a843118c16b541f879a0f6c1918db904c2365c1508c99060625b410f89250ba6170421984c11332035c46b92d981660b5a248c3cd07b60c8ca098db919321ae41128221085610b470f8e3d007619c403684911b2e0c0c32882a1225a4b643d544918c4a09f42488e6aa5b321fc918828d23863362248c29f1b7210b471e806d0ce210ac70f803b07b6085410f83d50c864b640c88825087a10ec86a8457092213dc2f787fd106e135c086833106aa24a406e8992a5b319c496c541982ba04aaa09c5d3044617041128263005610ac21686250982504c64c8e1f1c7a00eca0c8d9704fa0a7c1678c571cd60514a0ec0610cce506e321929aa83310ac70f803b043e0c0c4cd892701ae505e73588db085a38f415c800912de1ec4059877118ae5056030808ea82717042e9842b098210b4a0783050c96266ca0a8c8519120104a098c94a82b10ac01c84991c360c14216842b1c1a192ca09c66728230ae4932540f8c4a10b4215821f281e0c1c4cd89270932125c06b8e1309e2236aa07c223043e32146448c750c9209f414f82cd059e32046118c95006a018433386851112223c86b8771087a024428681d903ca068c63453fd993a1b5c9fe940d993a326431f83cd07b60c8c63e822307aa089463c8357066650241828c7504c200ac2168c89281701b442f5409844608944c9899100554ff6111822504c64ff40155407860a31d2a02c26304460894a02829f058a308c023802b0c4a) (ReplayFast.packedGroup 6 0x441c44482250446444c61a82b90d1112466a782c5092232143448145005e0b14444888f220e1dc495a92e7011e36340f5806100be37c4706929f1b5112466a782c50446087c1129113092231d40198689111e1dc49ff81d903c2079c6368c69129b014c8c44491929a08941119113058a4a9c017822304424b9c0ec81e10921253616292732569015e02b8d4e9137018422b405793320b149538999058a226c92482c5006a190c219921f087a14346a98a51028a4b9c04781d900ae017c10f81a519dd015e5288145011e018497381d9044608941318a1d059a2c4c67e805712992c4e10f81a494a3087c63481a503b207dc048805d18d9287610f814525ce023c0ec8061034a150467e49999136190c6118c430076266414f82b9055a30d461d8a1d243e15e461592bb18bd287687b8c630cca206a4ccc9990cc2198c332866918b6318c61d90f721ea4bac1668329184e30d409d83032285266601d86430446087c343920b111230ac86b91071439226e3218223043e0b0c4cc86872416222444790d7220e1dc444d8c23185600ec50ed27b087a30d428680510351266616192470cd2199c1618223044a435c883921f0d12223c3b8889b1846312c61d8c2b24f6098c61a8051129b10b4015489b806a07ac97393fe91330a9c6c44895885610b423b47ed8446087c0d047e1844608842b181ce8fbf190c3228dcd00aa36223dac6650d0d1dee111822523a512fe25f8dd08ec318a435b46a79ba2131c6ea44bf9baa132465f443f8ef609ba05dc0bb1a9d05fe219843e81b7052424a8a50817702ec6b8408d80ba076c04640bb81b60f341ed83230ba617042e7817f097e0c1c05d86a7009201142608539014e1ed43f687611c2650a40a48a508ec3119c70d87611c191ed61838499179229443da813b029232a4a0f8d008f6b145c6b447618c960ae433387608d4f05fc61840bb879a0f6c19180db017605fc61884bf009235642e085d300921304022830709321a9c2388d010292029c52846a788e21a9c0528a510292358a353c047043e2c4c5c1942311761a9c0c28ab88d4f028c8938a50897f00b46118049008e0114642940718ea31a464a82b900121ec40c89251234632342388c9082ff31cc05d80db005a0f341ed8323028a12fc353806102fe1de466a8de106a636d4155867125051de6030863f058a4b7a0bfc061084a0514183802d01721ed43ef8e1b00aa014c6ca8d0704ba0adc13787ab0f5e1ec400687790ee2037c0bf808c8fbf051407047b58c7e0b1433392a08d4f00b43538145060e38e416287b50f6e1f6c1ba83291bc2332487c90df1b591ed631f85d3044617242e085cf044a435c883826f1b22444c706876f893210ea353c1450ba6170422f84c10d4e4fec1838cc5093213c452846a7828a038470d82c5254e47e225fc145060e021406d802d079a0f6c19185d30b8212fc3b784972852393c02a82c51f5e097495a87ab0f5e1ec43ee877106ea0ca46f08165199a016c35392568edf174c2e084bf028a0c1c04283cd07b60c8c3b7477b8f621dc4973476f82d62942353c02d043e294450e88d9092e50a40678053001a05fc680443f843e2c4c2e085cf031e06145e48ab90b4614e21bbc43b228a023a19ac22504420d4c09a40e18932406205dc76f01760b146b640bb8ede036c3da80bb08661a9c3f640bb8f6a308c18383cd07b60c8c06d83d5066a0d6c6ba802d0ba6085410f85c1044a08842608c470c92475424c889911362c4c5a9877b03221f8421f812d021a0ca409b80e106ee02ec1f885f7049a1e843c287fd0a2608aa3dac0db014e089411083db07aa0cd4096835a8edf0f6c1ea833506b60ca406d83cd06460894110876f0fbe00b43da8895184601240238c85280e31d43248375225a252688387da912b0c1c1ba87db112a441c8ea826f0fdb1fb402a804918691fb662380471b191ed62e985c1193a316c18380490982388c24c8b83014a29423b7c3350652036c016876f280e1ed4325912d0f5e1f741ba83db07aa500c1ad476f87b60f5419a835706b6036c1e68323044a08843b787df826e04b23b7c051065200b43ef876f0fd924a68cc8d288edf08941119113011e1dbc3ee8375060e3214324940519291fb61948c9d060e450c73747df844a088c88987df01261db43b790d70fba01841ba8307190a31a46448649259210ec648846528511f7e02e82250446444c11081d90fbe07343468c6d1a520c1c24c90d28fbf01846868e4103ca4a7c70147b5805a501c63a8d9b028a0dd43ed87df112a1dc48ea8d8d00a633b49738223044207640ed8491839a346219ac491066a351a335d173011d0cd63358335056e1a9e15c8c52866b1a9c2488d75280e09bc3d787dd066a0894110813519651a9e33580db092235d4a038c2318ea192c01682b7225a441c44491e7192919ae63985c10ba6036c02484c1079a0f6c19184911aea1a34a038225044219ac3da864b04de1ebc3f687dd23aa1a9ca1483352832331219ac33502760dd23dac049044a08846c68499176e2e0c19a80a5025632da335c049053e19ac6c68499176e0ccc4948d828cd7012415c866b0932386a335c2a1053e011410f8bb716260d9c52880a312522ae40c28cee892335d42e085d3044a088c88984c101b6014402383cd07b60c8c33587b5190a)))) (q (q (ReplayFast.packedGroup 6 0x353c111822518e6036c14f82cf186a252470d8d9518af1254625c03b0606194450dd12d218e10ea4a4c5d30b9217042e7894921aa40f440e8667087212446c849499c1a3634333817fa4b2124206dc949124a029c35c805704c6012414180db1c1a132462540db844a088c492826301b600ac6a780a7117631cc0a485d30b82015c02484bb092a059c47240db9292353c06d89250ba6170402b8263009212ec05388bb18e605241ed83cd008e0c740bf90d5103a10e42488cb70992363a4a4cd4f01b624942e985c100ae098c02484bb18e605241ed8223079a0894216802b008e0c740bf90d5103a10e42488d4682ff011c10f8c571435036e49285d30b82015c13180490976029c45d8d4f18e60f6c11183cd044a386c24a80db085a00ac0238045063a3654683830302fd036e66a80bb899238e2053c057124a098c0248223043e029c14f82d1059e02ec63a8c95193a321464080410c8a47a444490d7087a0df42868c69008a06a205dcd4f00ae24941318049014e0a7c1678949193202ec71e8e1e8177174c6a78057124a170413180490976029c1e683db059e0c7414f8949193202ec06d8e6a9933098c1118225186b10b4056802a929332347098e531c9e3ebc93d86630c86443a053cd6300ae24941318223044a029c023802b085a3262053cd4f00ae249466c85d30b82098c02484bb01760f6c1e6831d1cd60114740927f065239e40a480a71c36363462b8c351292124273cce7919093a062e985c10976036a62bce1b0572363206dcc57188e029e05380da988f311c7064e6b8446089401586250c661ada66cc2f71d0239ac66c4e81808e504a735ce6b0a82387a73ccc75192a327463482b90cc6448c28b8469192139ae2298c571c7b0c0c2638d9a99b332341818fae9933358c6af84c71ae9317e0c593c6948b33646394925924a015c52284631abd29166a780571ac632641e683db063a24942e985c10976317c5228c729c3f174c2e485c10b9e32241818d909c0733541988db49b73360c1988cb698b7360ca1190f91b2901261118225085601240154925924a358c4d8c4c91965249649283cd07b6326418e8d6300ae353c2e985c1136236e425d8a45a846052410f8c5b143702b40538a1b148a037451f4c5ba8460524111822518b536e6a118149044608940248c5b8056351c1818c5b0166235a66cc3031a8d26c663c8c75192a0a84338806d044a0884970888710fe470c1464925879a32646b18d4f0b920f542e0842b124a321463c8c7527e601b43388041192a44a4444888721ae441c43f912b00120a341b084dd0836184c4eb492593620f341ed8c99063a174c2e0842b0976005c6b180571a9e08941109423025a249466c83031b19336624a80b312f526c61ed8c990ba6170421584bb1ac6353c1ea835519b226c4a118db91b6a36a46f8c667207936e63388331198a33546cbc2ad207926c64d884951a5313246624cd98992319264ccd63044a088c88985d30b8212ec02b8d4f18e608941118261008e00ac8898d590292125447280b312f6318e6a482ad1ad9317e2168d5e98b7088c112896d12de00aa62bcc89098e3272625ce23198a22ec6d44c47898e388a621c08f229246aa61ad2911b1930ae02f91df2355015e02b8d6c984f00cc0178c7497930adc93d4b1380a24efa4ccc543113519ae06e8a4c8ac3016c2328cd086eb21fc43d40579a9e30c4162805701760894110866b13322c4c01783750ac22f24333806114a23ebc26384c91b3632dc941813506a6360a5e4c2c50ba617242e085cf1b224ba4952805f00b639046d6917719911ebe7068a511b1915861118225222611d21bacc310176353c02b866b1626088c11283750ac2364c889847a8ac30b1497492a500be016c7308db3066a33421bac0bb1a9e015c618866b162626641ba8d470cd602ec6a78c3100ae2c4c3d7899906ea10b41628223044a0984889802b00a215847118cf917924462611c6310d6d2f260178889111e435c3b892e7011a07643f08bc88ac310b401782c50ac2222444790d70ee2308c86a92e7011a07643f08d308ac347a489486610cca158474047af93320b1495387ae9847088c1128261222600ac0288d0121aa33e25e4c223044a3464698911321aa34a23d7c02f25ce47e404781d900be01743f08d1d066a32ba1bac02f058a0c0c95a92e90f5e1ec402d805d0fba1dc41ba92e7065207643f08de1195d2c4e4cc82c519222c4c5e48c750066308c3b8888f058a1a22611d3ff011e076402e8c2297930b14589842d044608941308657222600ac642802d00a231a45e493ff011a0764611c7e118d92f263b6877121ae223c91c91e92252328464e86650cd21a4c6528c790dc6452a589c223044a3224589866700c2444c6428035283526660a58145191919ae6188d4f133219ac0a28c728cd702ec3688d4f058a174c2e485c10b9e19ac5898bc91b224a947204bc9805e0b140308a51011e4a646cd4b1398ea3224528c061255519ae05d86d11a9e0b141118225222629446428c9d191200d48f480610cd52946112822322260b145898e231c82199c5284b13844a088c88982c50cc63564528c02f2252223c3b88a1d811e01846af499980ae11946b445618ac24382248c2b92569015e6a78223044a015c2488c23188e444c61a82b9256a) (q (ReplayFast.packedGroup 6 0x36ca06dc03700ae0dd403c8c27017230ac03b80db005e31f46448c6d186a3274a05838f0c82320438e8ca081b719a402b807700b2029c01b808f0ed61dc443f888f247606ec1998dd11a42036c3538dd908d644a46e641bb80ae016401b8669014e023c3b591310eda0f6c1ea807906ae01dc0868085042a08847208d3d1896109422b85ef0aa606ec098816b09b611ac96b8e229857015c02c80a71bba32546da8e6f005e310a613cd710d26015c1ba807700f2016405386d118ca31cc6158329006e029c02b805901720dd403c8077184e323464a8c79186a199c91d86e310fe3284443923c991b015c02c80a7006e00bc047876b10fe015c1ba807900b235b491d8d4898e7015c05c801d003e02146b8863b0caa11d2632c673006e30d401792ad1b6a34dc1cb8e74986b31b463c8397194930ae1ba8d710da202141108c34984f38e495b8c8886eb02e41ba8e39199200dc64491f90ee2223c01b868886eb0dd46b88c27005e319426884c9193a1b446464c2780ae01640538037255921e6245912a90df19c443c437599aa34546b8433d8da235c205cc057010a00dc040807b01720b5c19e816511b50cf602b8081017201ec02c80371ae21b4419e8db51b06368c9748c78867b015c02c833d1bca39bc6cd92e919390cf6613805700b2029ca12866d23560a3419e8cbe8173015c03d808100b200dc6b880b90da2117c1ba8de51b4632fc9428c7c86eb00dc1ba8cdd19aa32ec9198cc486eb31cc3b5877110fe223c08d887b251e39ba08dcdb51b7a47a46d440b9810a015c04083d500f60f6c1aa80a702ca21bc03d807f0102016401b80b9192a34dc66a8db51c0635a205cc03700b2020403f807b0172088467094211462116c530811b197632bc66e8c65036600bc615411b98e6132c3b583751b7902e66668d31191a36c4639802f01720cc408d4ce1803a35c43498657003e19d431d807b00fe020402c80371a0e32ec6578c650cd200bc0478771111e0e5c3428ce30c821b8c6704d07810200dc639876b10fe43e46a44c73a3f231ca437c05700f6020403f801d006e35c46d18cbf1bba31f46908dd50cd200bc94391f91bca1db43b886930cea435c44790d5072e37346f6886f247a37a24a4cdb10662333201bcd71053e00dc4928949048a015c040829f006e25241228057124a01e468382c519aa38e468ac4d1099239bc3688e4e9a0f00dc492829f1292091402b80791ba232fc26884c91bca2b863688dd4929325246ee82bf1b11252616282b71b2900de01b8c30848b013412248998caa10ac6c982630ba6088c2e485c10b9e08940298cd90056364403e86671a3207842a6902f1046440c8888451095a11e23bdc1f5016d091632b831904f900de14f8037048a2524055877b01291fb6258915a8c1f056402b44bf843e089402b915b0d66040201bc037097e01cc0388d1d1a420ab469b44bf806e088c11081cd1a2902ee2d3860e806f00dc024c00f0086015a01bc7ed15c21fb401b829f016e01240ac8899035a0a7c11185c90b9e089413190f7005610b42bd858d097e0ae405d4ae180e62266a118ddd1132368a3f6c29f0cae09f418c87ec806f00dc0af87ed80ae09160398948806f11b40d6829f0b9217042e780b708e2119c02c806f00e615cc3f6853915c237e432b827d063200dc70d8d071c72091472d403784be19a41568cbf18fa37646e8803719e537e62e785c10a7217240d685731bf2387c71e82451b260a9c72d4e3d9c720a9c6c74e1f9b1a0a9c70d4df99a0e0a9c6764ae18b9e170429c85c9035a15cc6d98dad1b5233bc122c54d0a2e077457042438486091490e4de183ce467a6b4c02f23f202e408dc11b0ed5354e02784af22b533ae1ed83cd043e08940818107009a0c7a66cc223044a098c040802a8efb194402091472259186e16381df012506e62d084788237097c3be887f051a046c30d81b90019326615286690d3532162fc824c98eb01ec6f04c698c7e0acc3424c63a836384a625ce411a7a36f406d8e60986b05ac0984a4589e204c24bcc08124fd02ee66a80bb1c9d25266318d4e924b24946d182c51b69249615582b31bb9236e05383cd07aa236c524841b0e9e290a46dc5c90b82184a46ad1731145234e19991dd2355233e3fc8870882b1c442b840db83c2153489d40a780ae353c639813b028a32cc0378c3080af029c02b80491a9e31cc09d80da814f015c024846d014e02cc0568d4f07b6088c1e68225082a00ac130831d148a235a20ac04900ae11b405380b501660a7c6a783db079a087c46688cf18e6105418e88d301ba236a20ac3cd07aa0b4c20a8d53075a238a469cd471896356206dd41f1965029e02480571a9e0f6c1e680a704c2098c18e942312da036c181941f04c631e41ea93e918ca0cc44b840db843e24841308c7501ba03544bc84e911a5029e02b80a7008a00b46b680491a9e036c6398d5919d612443d88191234611c46b440db808e351a053cd6d1a9e0894111802b014e0ab43bd80951a91029e02480a709e22352053c04900ae08844a3821f1246139c4bd941f01ae0454632404981b6393c49280a70cee025402b892504c6012406d8e130c8632346a78223044a0a7c16882cf1bf23ebc97c910711122524015842d115e38c24a4cfaf1bf201141be8d0081b7015c49282630092) (ReplayFast.packedGroup 6 0x8846c68cf90c8a388c3318685111e1dc4049808d03b224a23d6c00f009e1a9c026804b085a00dc6b887af1b1a33e4662864500b6023c3b8888f0d0a0e0c33286631c4e38b43d68e228f5f003c353804d0096136c2168085006e35c410f87df2256122c0b4810705ee1f843b68771220e223c00491e9225233b433292390f5d1f86047805b19651f7e110881d0ee6023c049805b00ba07648cc8cae8f5f366c6cf8d9d0f5b1a4c371865322951a9e1108137029605048ab8cbe8d37154c007869b026e052c0a090fc8d3702e42a9804b001e1a2c06d80370d36023c049805f00ba07646778d1d0fc2079c6d9469b8172154c026804b009e005434580db006e1dc4447869b0d4e017c64c46a78ee2223c3b690d7085a00dc6b88da9023633bc3498675247244a46e086650ca63714371863a8d3736349678d828aa71a2c06d842d017200dc6b88223044a33642a9848b096e1a9c34d87ad011e1db43b590d710fe234c8958d8d1b52098443d802b00f6309a3d6c223044a016402f802b04c2360a34dc0b90d16154c35380db085a336401b87ad0d351a9e6b8821f044a04dc0a581010d4e431c46947ad9ae212dc24580370eda1dc486b888f22564b846d4455381b610b466c868b017200dc10f82250212456c17b81370aa600243d887710d37023c02f8d488aa7456c09b8d71044a087c0848319085a336401b8d891b06017c334808f0ed61dc443f888f10f648ec89485528d17036c21680b9006e35c410f8225005a00d4019869b19b2052c21c84b702120bdc18c8d830d16450c2a9cc27065231d221ccd8d0cae064618c828081b702e40428d7101b6064421c802d006a00cc01885530f5a136c3d784b71ab11ebe10f822502120c646c68ced0caa114429684788f5b021401b8d71043e08946218c4b02120c647d78d8d19da1954228846b0a6a22646ce8c5b227a478a21cc0371ae2087c11287af0fbe1eb409b81030fda040461582f70632207421c8fae8f5b1f7c3d780371ae21eb4030808f0eda435c50e8c2b891644ac6214a1d806e0184047876d220e35c410f822502120bdc18c80090da23eba3d6c0371ae2087c1128e3109621fb40ad810919920bdc18c805b1b1e023c3d680088fbf1ebc01b814b0fbe1db450e47df829600dc6b885d3043e17242e085cf044a435c8838c2b1ab244ac245810905ee0c6400487df1b2130ae0a584db010a00dc6b885d3043e17242e085cf044a195425b8451021211e429582f7063200246c88d9d00c2199c320929a8f5f35c401b800f009e012c0268c350f5e122c0788c2b21ae44ac7068c431b1a052c5284c35809a012c007803705ee03bc61591070012351a615cc2b044608843b68821011e024409f81d91abe199c22b8543216e073c65481db195d30ae112822100c2017c02d8dad19920d4c09547af809a012c0278037043e088408381370f5e1db4047809300c201740ec91991a591ebe01b87af21ae1f7c67e8d8f06fa48e490f8df51c8a1c8471a47df806e50720c8c0371ae2087c1128dd100c2064434d808f0eda1dc486b9107111e1a9c46981090fbe45fa469c48b096e44ac6e646a7806e35c417b83190012362234dc21f044a234a0c8c0611ae2087c1128137032200b401a8103096e37320c8c137006e35c410f82250322040c080848b096e0bdc18c8dcd2256362440e8439887200220c8c1370cce032401b8215043e013c02687df1b9a362434d810705ee00243d587b12262064422b843b08fa17bc26f92948d37013c6e68667006e35c42588dd5207244a206dc0b91ae2036c09b869b1ba2379403086a7005a30aa353cde50fda1a9a615c667019200dc6b88215043e013c0268dcd1b12131c6ea84b1020e0bdc00487ab0f6244c40c88c2a8d3704dc6b885d30b9217042e7813f02961a6c61a910b1ca61fb400790b6986b199c01b8d71043e30d4621915b020e00b4027804d05ee36343229264986b199c03080c9006e085401a91e91112221c86b91311857115c26784cd25291a6e01b8d71043e390471884b10fda354c083802d009a383417b8d8f23d2442400440db817200dc111822101b6098c61a8c2b1c82198c34d91e9111e1dc4047809300b201740ec81cd1a591a6e01b8d7104460894706842b009e00ac2a980590d3530ae01b8d71043e0894030808f0eda1dc4883888f18ca31b44578e23185612dc00482f7021131b63338037009e44a47114c65806e35c426884c723d22944625804f009a1eba625cc43043e089461381030212056c623c3191f5d310e25884b71c2530d613180371ae2088c10f8225005a00d40198c2b0aa613446138079005610ac3d78319021212c42638e128aa7174c10f85c90b82173c1128d910aa63832615c21f044a388c2a98d9a984f087c1128cc50aa632da469c02d11a506ee0ad90b681b702e41ed83d506ae036c6e88de509a206ec65f48d3806a00cc6e68d890aa712dc18c810883770884353815b0261036e06d80b9037635d21bac4b708e906ee02f80371ae2087c11291ab10be234c3dc864305ee1dc4047802d021212c425b8c471c25036e05c80371ae2087c1128dad1b7a29446c18319009a042425884c71b6102e601b8057014e016405c837500f201dc6138c2b01b631e46d68d1d1b7a00bc33384c7011e36c43b587712262223c817811b08d6))) (q (ReplayFast.packedGroup 6 0x215a6c1cea51ae23eea6bac47b244211ca6b8c073052935b622084b89ad304542fb824c9ac7168c29e4d5f8c0a102c3a34d59822e137c0aa4c4b8bbe312a6a9c5ab0e55353e06c886789be219a6a4c5ab016a11ea67cc6a519f1351e177869c9a7b05f43788d018b42340269bc6cb0dad34c62d193b29a5b17cc1264d2987e20932690c3e701fe0c8a68ec1b1048d346635c810a9a2b1b2c36a4d0d8f522522683c1bd0be6092a680c4410a7933f6379888099f303641874cf38c3e1c62677c8050f9133b61a287cd100d339e66c86d499c71bc439b4ce185d60c7a66ec0d927c1336636286c90c7533561fd911e99a30adc9784ccd80964bb2634c66918d1332610f93e6887f00e421f4cc585724ba265fc04124d532ee00891829363179c4d8469b81021a6a3dac6410f6932de27f93ce9967048c9e24caf89ba219a654c5f327f1038609d80e0994b00bc9734ca185624b3a528c2bf14a132760209266993300fc9364c9580ca48c2648c0412519323603692f2991300fc91c4c818cea4ae263ec1f7272131e61f3930a90db0ab487c406b80d621b263ac3e50475064632b8190866b196419a4c73885a3362636c05524bd319602a917a98c7100c9eb4c5ba3fe4fd2625d07b047a02fc8754c47833e08fa621c187045530d61b7841298630a4436490b2985703d49dc4c278d96042a570cc931922175250ecfd70495286e12692ff02a928162f981b3049526c62bf909e92e318142058742929311f42db49298e060e8246dc07922d5234e2f0823c9133035c116487b88121b2c3a047ed8bee1d0c39f83eb0d724cd412647e18e1e47423efc40b0c0a042c3a186c723a11eee20591a48f5f0fb43d6c2e1078906460268190894b129425985d48efb00d4321919f0cce190c8bf80351112221c86b9131087a160444d46a78bee43ec124469b8cfa4384301868b853a095a307c5ef09ee4f6c2ad45c9806619148cf456180be48ea25fc6431036471a21cd0d724950cd60298fac842b0104328843c837701c40b981f503a5026e04d81bb058a0acc79941bb9e820aac79b409b9d163a341568e92811b166439540578f760a32024c077026900de0468c31037600dc037860e806f06ec02480371ae2026c02b84390092088c11280b3042a00ac2168560842b0f5413193e912e2352465983311a9d06ee6b88049097e012419a80371ae217242e7807500e6028404f806f00e215cc34580a7042a456c34d84b703761632345c3d507b60d541108a41141228b452381b31a4234741988cae8377089410f810105ee456c24580370376154e328868a866b154c23483348d37087c1128319020106ee0dd8e0c8d17010450d4335811a0cd4618433b8caa013c25b85a108a10cd634580371ae211bc238869b00860cec19a8e391ba236b47068159227e332234dc03700ae026c05088da867700dc6b883db07aa010c19a80b302b2026c1aa833b136225246ea468b9ae2154c039847100ae010c19a860f0ac3358c4d88d5e8aa7023461844b19112441c19e443982be1fb219ec0410ca244b219dc223044a25c44b9802a866b087c11281010d66040a10ac1370fda029a0ddcd291c25046e00f914e81b7063c0c58a04817320743b98092811b35b405c8d71043e089406d8553011a00b401a8033188610e4084845f188d02362a980db017235c40dd8215011a0cf46b8842d19b2013c3688e12811b02e406d855303760854216803702363364027804b009a37340468137027e42dc662411b8172036c2a981bb042a00dc11182250236444c22f8faf1ca637546d886450b81046e6d4856100be3734662813f011e3734a10811a842b35c462180c9006e085410f8225001e0164040807b0212456c3458319026e117c6c6808f1b520cec66241bb8aa6036c05c80371ae2087c1128433066a06ec007805900f61a2c25886d10fda042409b82f70632023c3be8d891b72046a345cdd50d3636c20ddc3350aa635c40dd833d8da236c402f868b006e19a419e92830d37333409f942510f51a2e5708d7083770cd432184330aa6036c21680b9006e06ec6d18dd500be1a2c0258cf325ba11946ec468b9ae212c401b8223043e08943f6802b021204dc13082f70efa36220ddc561284206ec02d811b0ba704fc047411b8ed61dc443f888f2476046a0ddccbb0376170602f885e8ac3043485b81bb026e056c3318db100be318a19ac55301b610b405c808119b2012c2e981371a9e04fc19a90b719510cd619a8137010200dc09f81bb0b82198c44791230ee2145c0c58091216e158219ac42d19b201340258081066a1a2c34d8dd5027e333234dc137006e35c410f84b108ca041c17b869b00b604fc96e8dd88d3732dc9448cd08d1733cc09f8ca88ba702e406d842d19b2012c3218553006e35c43d785d31a0247a43688d0c8ba700dc06d842d19b202e4025804d0c861ebc0408553010a35c410f85d30eda435c8838c2b0d160cd419e8faf00120bdc960468b81020f6c1ea868b06b64372345c10d0b81174e2168cd90096190c3d78081011e024c02d81e70ac20cd42e0d1e90375158602d8561199906ee2e985c90b82173c88581bb1ca5154e06d80b9006e1a2c2a9800f009e012c026869b0d4e1eb419a808d0c861a243d7c2211112223c86b8771087a023c049805d03b2062c8cc8ce6811b) (q (ReplayFast.packedGroup 6 0x456637e9158a8b31bc4a2c4347808e09fa1a1c34707820d0aa32c7030e5538c62738e30a8c750742e5911ca8c3518440953a3831e4e8aa30d3ed0825517e37f872ca8bb063c115545b808a0682683c3f71a0d51662d28726a8af06fc1bd526380aa498aa2ac7970fce0e129b0c1bd0be60e749b0824aa143104c8508386a8a71f9c3d1533ba6760e6aa28d0c10711513e009801b016d513637f863aa89749cc116544986460c7ca23c04d24e951160289124a8870504752528d9dfa4a3479c544186b60d5c03c9156a87f009400b8100990b0ffc64244c18bba13042e5853ea87b16ac23d5439a87230d2a1dc4132873500c40354378f2a30d2a1ac1d11f0145de8bb8ad5075e2e72a19c45908f150c617880eb234150be1f68412a85b0434973542988661282a13c74b17b150960db81b116f1508e0be823ea5ff4bfc123542188ba1e8aa0fc59109fe507622090e2a8370db45ce54199cde4deaa0bc9d70e96280a4ffc9d30e9627faa0ac26504c60d5aa09d3610731503e1488358a81b16ac23c540b8e0e1cf2a04c4ff0b22501e2ee84410a6d501689393cca807422c9fe540189b61b5a9ffd3fb00fa0d529fec3f71ad14fee1ad829b06a94fe63028830a7e73abc75182a71d414fa6007812ea7cf10e444453e1802202da17ac0c305e94f6e3a58b7ca79f1a7c87253c78a0e17529e2c7a325f311740f749e193c22794015518187fa045c36085f509be11f49cb430f861e460439b4db59b6a4be45f053b38d721b6a84bc5f5212d4eb635c86d4a7230324865538d81b21a94188535b8f4611740f6535991861cf298cc2d505ba01cc87a531585c24b22985c30f25961f242da9309900a127a97cc36906c62f12979ce4f061d1d7614582890eb94bc603b81cca5db0b84185508f8b26423a974c06f016d4b9e301825a8b6317bc41a884d09ae16c42ae52df86c60b8496ec3fd022e4eb296bc40321214b269bd918119f14b06727830aa5731d4c3d052b7857a4122939c79d24e5053606a814ca56b0fec1fe8b7c8833101420c52ab842e1e6a952c6c70e811a76361869ca54317342df8538855f0abc7538fbd05663f9294ec4590aed4a6626f9290a52b19ec3924a1d89ee17cc50e5291822e054a893c3f7224d41f683e8156a3f34c240f9502ba4ce010c8fc4eb79d6e40ac9ac8eca9d6f3adc15982bf20294a3e0898e60a51b04e4762485790ae2e741b38be09d7b0a548204eb79d6e0a9c75e445188a24acc027831ca513100c20c528780320a52942c5c501d2031a941c59d0aed49fe0d88f0ea4f7422c8d25273916e1cda74ac1b71d293b3676787351d9949b612b8077212149ae05b9267008a08da933c043016d31169328c4505863152932cc411b960b1c6ef525f8f0a08b292cc3d9063945e68b29178a4af022c1428ea2a48f01bc05b80110255490e8cc8071016d0536116907d02990abe92182b1055e3aba921cfc1058e3a8a91dd319045548e63f78792a41301bc90452318b3a460a84ac3fd0d8217d48bd90950e79489e03881d2a4434d7c9018740a43b210c3c6521986b648641aa521180e602528fcc019020545ae16e82d500e645aa8efc7ef0f1547762be81f2a3ab0dc47e451d381f20c7284fc581213d47463e687ef06821cec1cd517b8d8245ea8e1c1b1073946be0d68256a34b17e488d47558eaa46ba8d1c00f0529460e90190dd052a01f42bb517b822e0d1a8bcc1b70e0e0e7a8bbc3ad07562aca442c605081622128adc10d05060d6234ec6a90d39453e2d5872c810f1b3404351498d660c823efc10b0d861f7a8a3c1151f7d44ee8e48898a24f47246b4511f863a0b7c19f51118d660c7a887c04f0a71442e03780770415442620382eb0d964d746af90f7216543f62a08576a1f3071c22d8576a1bf201c8458d68a1a70fc46b450c78b76172c26050b7880e4482853c2eb08121b2c43d8da90cf642ca846c3ed23fd40e639982ef07c136562fc8d949b8b37140aa50198386489a6eac0ff1ba93cd61428f349faf102c08692429f7f429c3d24fad82a63cde3b387c89e2f06fc9ad4e938fde0eac9a34e8b8b2a13fc4504e8185be0c7a73cc339073539d61fd824c9c1b04a47064e6fa62a353a735c11307f634b2730c1311e35396e78e939d1f79394e1428fbc9c9f1f1c3cc4e4589ce1acc3694e41821a1eea418d091017e364a407c831101d38f62f185d49c73030c6c94e358bee446a6ecc79901ae3762718c4410979353e3528d4e9c5b0fbc1f88b609c4f4f9412b4885910a01e49214e23a116445270fc2850756410270dc4431ae90bce1ec83cb07b60bca709cae7037a2a8a706c1270055380e12b90a503a537e64cf89a30c7537d61d589869bdb0a147994de98d5e1b726f2d11507f64e326eec36305c21a9406c8cf90f9220144334dd9905e219a6eac5e1047d374636586da9b9b0dc41b78b889b8b1d9c4074da986ae36a41ad4dc19ff63ebc1538fbe9b7b3c6478b82a71e4936e6027847a9b4741ec6d1823c85e742b417983e09b6b0da41b78bba9b6701348bc4db180f611da6d6c07921ed36a603c80949b47012c0824d9f847a41ec025916e9b3b051c7734d9b885610b42394d95822609326c9c2572122364603b812e9b1f42342094d8d809e11426c4c605081625c412b90910e2201dc908485786e20da45c947918f22) (ReplayFast.packedGroup 6 0x1dd2912c0772449200e1fc8802a6a30f9c9a850d980ee4362abad2eb05ad52561119494aae717ac2f68b4caae3006400781089d8f3b1c1529044aadf17ac2f685e716f555b62f585ed147955a61f88a04aac355845184e75822639d2aafc8991631040600c800f0201542e33e863a827b542c09e8e89028a3b620a0c4b70281510e91585709daf510caaf8e8902963c82760d5691dae0ab4760555b8042004c0824ebf85420adc75f55519bbe3104932c2b31b490b061609264988b3a947e982b31f750b0662282c1058a37faaa6d54d2aa20dc4aad5551aaa228b2ab5c6570d6d44f689e8560aa9338dc6498c511cbe552472e556985560b14829556796562ffc06b8a6eaaa72cdc2c28a929d0f3a1c568858318013a1e2c2857f15a536767438ec502923b4a611c36b18b52656aa98d9c9323188c611468b8cf647dc34548dd81ae2bba46bc8d711be26ac1b1899491af264446e836111ad26461b7836913215596078802aaac7189c31a86b6a5f7195c97d47618c3e1d82ab0cd0714c1557ea21813f02863aaaaaecbdb1636226452d555b945e0dacaa65557a7de1ada742c10902d536361b28eb6828319546c6413d827e04ec7424139aaae04f477681391d5504f609e81411d0955663cf824aaaaf3c8476c81471d11510e78d94431f9d555606c80d515e93ae6aaa8eb9054e0afc7604eb99d720acc80d5555a0763b5c1529052aaa7554c77681451d55554e0a4814b1d0936767e78d9d1d4955461b78b3eaa8b195435b553f86c62f7aa9ed53f2a79550e845911aaa7b550ca9e95451701550e5da8b8d06da296aa9fd5432a7d553eaa8954f06d20dc45a05551946228cc1b28a2caa9f2d6c1b38b4291a703d4469554d96862d441b68a32aa970ab46465549805e05143bc554787da0e6a9a3c3f5268d55161af836314853e6e2dd817a9eeb3e6c76481db1ee954fea9f8a4d06d62902aa1c36f06d20dc45bf55418bce15628f9c01923e54c3e352930eaa7f0d841b28a3eaa7b0d9c1af8a4eaa77177c63c5539a8ba54de8e48d06aa6b006c00781a8aa430fec10c9520a89b1bf4a265533815e05a2a98c3f307e22df2a97c3c70e8554b61428f96aa570fec502434186be0d02a94c32300a24d321a0c2e10681548e6369389231612f29adc1852a4a548c152935aaa4f063ca2a945caa4b06148d294530709548e1ff81b128264692a90d08b0fde1fe41238337073148d691a8f92aa3f462c9838236aa3b194c392551b87ca4712a8cc19b047d53561fb94d4996f177c65b411ba97a046c31d55178cae0a02a7fc3e529495096a7f83e0825704ac9784e13a84a384aa8ac3a7074a2e728e9c27123a5544e2ef8538aa230b84972550f81f2066411b550d88160d740e9546187da51821cfc28506864ce41cf53e180de4f84096550b9dce3a9409c8f1aa7d300449f4550983f6095aa83c40527355416008800f02593de613f801b0c460dea7b7c047016d04ae010801b0255046e08d802502553dae7b78f79054e3daaa81d13906f554061bd83e0a6c30fdc1d39360a9ff05dca7ec6eb06f553461fb9360a81717d408b94d0a2cb0fe4383940b22ca4d1aa7dc3bd042153e61358b9ca9ef085c10c8afaa9eb194c38053eb8bc206649f554f3838e01bc1084e278c06389aa78c6c1293537561f38dd4a5f306c497c54ef831e3da2623c5df07ce03e462354ed87f2502aa75c113143536561fe8d94a91b0614a464e53874e394a8d3c603234d130698993892316319498384c0a6b70fe42fc81b126b6092aa74c26b1f4d539e0c594cca9cb1bc42be94e2a7d703ec11c4883a7d6220a994d3290e6d538e3818722a9bb1c34a6e54e18de21c8aa6fc70d0e264dc2a6ec71327e1536e1958398a9b3164c38051338cf244caa6bc18b2785522630f9488a9ab1e8c3f991c2a9a70b843a9501f87ca407a690c6b31a41470e1d491c2a9a31b04a4354cf8c3e195c98c51b18c5646c2a66c7a129971f941c454c987520e22a63c599217d44ee89d8d68a98b0e946c75461874a5182a61c27305a93a063fc82691d0153061de82daa97f06140d08f54a90b5214a2e54bd8046007409554bb8042006c097547d8e2251f2a5cc3a9073952de1f194a48b5f0d149cb87cf0b5e1d4a971c3451b924b8aa5ac0c9063952ce1fa87f8a9631e0c94c54af842e51c2860d0c1265552b699594ab87ea1e6aa54c18528aa4caaa53c04b03415296202915ea9475174a50d0c127451bb6376850706f5527e3c9908b28d5527628486eea9370fe4a058707036e459a9c7c3f9271e0e82a4ccee91fc205247e452238e56488c3964cbf8a2e32faa4bc53d0bc55256398837907c1524e0108013020552461d48384a91f1ae4a43540b8be2502a671c69f19c542861d290a0a91b062c59a40a984e202a416e548b84c2098c16a54898c421b3aa43c47d09be135aa42c18f28a1520e097825aa903010c081547f87c6457aa3ec593234d51ee201939b87c6106a3fdd39b0ff54efe16a93bf05b532a608a8ca8a8f317cc60e547785be0a0c1aa5475a18208a2a39c3bd1f910df61be8fc8a8e31f9c3fd546f8de2423aa36c6b90d3e1b5297cc3f70fde422c1cc8247050604341aa5141a5f21e5a1a6c04b22810bd61a682f4907b1ae441e53bf808e4efa8eec08523b951ae1ff8d68a8d30c74a33c657068d))))) (q (q (q (ReplayFast.packedGroup 6 0x47cc0e9812f02e632aa38dc47f0722569433d87330e621974215914b059a0a7c7028e090d12221c89891cf098e37f42358dfa872311fc166829f113a0e446f9871b1c0d120601a8889111e435c3b8912b011e122c09b8145027e320c8b78cc287232274333829f090200d43be8d1318420e440f288269a270a7c38d4827915e222444390d722621a44895889b09ee148423e85ef24ed1c6e32d87310e02143445790b90d21120644e8e29090207640f581e503be386467d8d2b0a5e1eca240cdcf0cce0a7c38d848111351c6e41388250ee6223c65288a3190e064471044818a862274714847f00c20a7c38d8d2b194e38bc8e78e191a26321c344888f0ee20244018848119f5344e9538ca4994f1cc439787198cf61c6238dc54d00d6386438d8e2e913b356c14f889d0df61a4244ec64123c111fe6a58069186611fc43f95aa8d23190c8e644c386321ada23fcd6f053e354423f84c30d222272261c03518dd11fe6b784c3194e1a4423f8d788d23017c14f90251ade130c6a8888f0ee247944439131235621b42b083291c4a331c64380bf0d220e5c695807719be383c8a691970a8604dc8e5808f006233ea66fc7330e5e56ba348ce250e661cbcad38e2e88ff35bc2618ca71112435cacf866904be108c8e68cfd053e35bc2618d51194e223c3b880352b22052c44490d700be44ac8f28561065646ac350847f26121a42653d59f053e4b42637c6430e62196c380850d087a42e496844c39aa2017c6b7829f2356130c6378e550296329a665c68522e65642653c05f235621b466f865d08561ccc2e883df0b8e16fc1308ccb1d0644cc72192a723ca024c64f81911cf631a44439131229a06dc69f8077194d332e02f91ab10da337cad28703072e19fc69f807b194e327c95391e4994f017c0c880bf1cf6444c6348173111e343c3b88031011d31be6b7829f0d1235bc14f805f10da130cad286731996158419492a7194e0e5c8f28887226245342a1902518de36446898c6698df344c6374d9180d20a7c2e383d700ee476c8e58d91026e20c44ca4d91811e4b6c689c1910db9329e02f91e519ca3964653814b011e024c01881d91a2606448078c69110e44c48a68543036e350c03b911699975694339867510da332c7258e33072e052c69792a700ee017c8f2808f191600c405f92f519fd130e14f805f235635bc43695a50ac20ca433495a9110e223c3b891e52b6619d433984c31996392c645839702b602fc6c88d2e8987569414f8d6f0cd221b402f91ab2b52221c447877123ca56cc33986752262409403486d1098611ac4368e692a92334c1cb815b017e4a2c69a44c3a29a150c334902f0986473c6a18d1319ca01dc8e555b3a262337c64f846b08be056c05f8e631c86465c81780771a7d56a614f95a8ab6307648b8537983d6079468252db805e00c4635502580d20b6a73bc66900be221c44791310ee2115c0db92a89aab19a491e4cf19cba435c8e343918c864b6a146c7130ae101a60348391051a38ea1c8c069053e56ac43f82cf1b6e377c898872f00da32348a691ab065235542a191b31ce10a3616782d300d210b46ff8db7071e34e439985d107be171c2df8261051a119c6788391226639da678c6570dad0a36044937880d356ac898887f05a60a7c399872f1aa21a2444490d719e24094334828d00d21cc42e3872f0b9a349c69a83911a8656c4697857300da1c648d586731a7d56c639985d107be171c2df8261085a19e489995a50cae196c6958d3b1a82191c2338d32851b0a3469395b10722350aad8c72f08d234bc0368c8d229a46ac1948543236634fa146c6690e661cbc034c069071e0e5c14691ab1c0a382419495a699e30a7c16786891112435cad886610cd233c46d755b1ab563544398872f2b6240946aa95b30cf215bc38c55b3a2620a7c43f91ab051a0ca4398872f2b661c643398d76ab671ccc397854308ae56d26aac2d31aa940961678d4a99e30b3c21680470e661cc42df85cd04c2569431d8dab0cb6370c6448cf1037607d40b98563204956c6ad880892b6556d6ad38e42ab670b3c6b0806d1a9556c616782d31aaa352a9bcc2d308d210b4399873104c219d49bc863a9aab35541c88d7eab5f19d436755ad83ea45c2ad5c29f110e56a63448d6eab4f19cc36755a58e661cc4130842b0cba18ea323c6470a2a124c21b55a39cf647a471055a1914648f473e4daf8cce19a46d74cb59a9635444368cb4ab3f190c3208e28a25b0c14896559d80ca0ab41988056ab3746d4817559987ca08daacbc67705ad481e2ee92070a7d015e33480569f4b4fcc15f82b31f4954861f884132a42201a9acc5f907fa445436087a726b156562028742ab2706c488d83a92789479601782ab23c9564602f82ab011d47c68f8855ea29b19c48a64927893200ec493558f8816095aac6c26b076a408aac5c5dd0a6d5626868860cab0f179c9e192010c19389e2018e26ab0b0eec8a75583845647241255581a6564724502557f88121d02abec26b1f5d55ee086845309a955e62d08472aaef046499a549d87fe093a944c3bd229d34c62ef8d308b930afc2e4513f855a44fa65dc21f197534b61fb8d2c9e2f0f949444c81832a3c5a1edc379293901fe03f8c80879b0f6c01b869f079a0c8a05ec06d0179207e036881e84870864121477587ea) (q (ReplayFast.packedGroup 6 0x214615882ad1b95205640a8d1f055a348a40ac04700d213c492e478b9b560ab46e7400b840a199c034807300161e2c28a851919f6484430f85648f17011c03488512409002e102959f0f1601cc023806907ba0f5c40a88171a8634ac28a800b10a307643adc4f1016d002e2a5800b0eb5205e039925d02ba4fec6b84815840a15f4acf87290f17199c1028069242a48ac3c5902f1a4e0b0c691478b8cce46d238dc8171be519be0f19204840b35ac23882050582169c102866e843b463c10e466f80d20f3c1eb872f0c7b463c20b821c8aab2224443888f21ae44c43b885548c3720d4a0545558cce00d48e68481113610ec27b85ef08fa214222ac061006207940484435858637aa102c2051afe1c7c2298e5d0cce386472e864300d216fc2e684f108ee107c29b8e65052610d46824293808e080410dd44f034d0816229821b040a397430d8476840b086c337842500d21c8423884550aaa315463086430d02222444390d7226232240358c2d185e159410287b30a1a0a4a2aac21b08aa19bc03485550aca081431e8d6f0d02222444390d722624734035850d0f66345a2aac21b08aa1c8433780690aaa39cc6848c89102a44c4035889b1a72150c0ff87351cda195c13f86df8026003c0e94555806a018439083a30cde190c3408889110e223c86b91310ee2473421d806b113611f42aa85510dbe4aa438d8c89183e20043c581ee8e37062c68846df858a1b7c6448dea8dbf0b1467a44558e4238742388c491c5213c4034872f0e6a388412286d1190e373c7128145058a1cec525443590363222149c64300d2187c32b92bd0526318473e8dc3239a42e463442938c861b7c340888921ae1a4421e84370526316210dc21b1ad508764518b9e843735bc38d821b08e20b0210dc66f2252221c26d842500d21cbc619898909ce13bc2cc85a1174e2ecc5d88bad086a11f42f4855108aa18344388801043608740064c3380d20f3c1eb872f09de463c20b88a28e371c0c03483cf07ae387470c8df3102e1c6c20b8dcf082213bc451c74917391c6e70e8df3102e01a438d8725257633ea40bc2c31b9d1c6e39784710b5631240f28ab48c37011c70c86430cde16fc2e6841f0a6e39943408889110e435c8988c8900d63414ad68d348acb014413f44c39cfe4aec68744b99a164aec73e437787ba0f3c1bb447f80d217442df84bb048a12e21bbc15f06450a4603483dd079e09e413f8657064509d64138da4817315046d540699866130c14883770aca11fc14f8261104e195c32d827304ea02e4034448180ba077c95440b99ade04dc01a85d10b7e02e40a2813f090212e4647916f199d12062328d79006a1a2444490d72256471c2458c9322de334a05ccdeb1bae11943448ddb102e2222034c26108fe209c13a865b09860a441bb8565059a0a7c2df85cd00d2377c6e58dd70c36119429b871a80d3098423f882704ea09cc32d80810cfa130c1488565059a01a414f80b91ade186c693805d09021a2230dc689111e1dc430d8d16817302e46414619a172322205cc5bf0b9a119429b871b006a37fc7398e5d0c3202e42bc471b806a1c6c7038dfd249215e238dd2af0c3307648b893788987356c148c29108fe098438d43778aca0a4423f82cd053e09841bb865b104e37dc71d8dd30296186470784c30d111866130847f06ee196c41382910c3238fc71d8565053e1ccc451848b092a1adc18c8c8a9147190c01a92490875186623f826106ee196c41384db00d211d42b2847f052209841bb865b104e374c0a58e3b059a37dc14f95a50cc2228c261c88f0ee2186c0498d2f03b207ac0f28e3719fe14ac3d943778aca11fc1668069053e098430c84c3186619f441395a50c7a329c1bb86851112223c86b8771184237cc6e78d2b0296186a1bbcddf1c3a34e40a58035092601741bb4ca7810219f496384db08f5320e963847a98670a446b04c21806a4942261c29108fe0984261871b8cba209c6b044c38e3618642b2847f059a0a7c261865704ea38047108de31cfa56840a58889111e435c3b886911912186c049850d1a1656c469d44c38e3618642b2829108fe0a7c3998261104e391c707923d006a40f44448c8b21ae44ac24584c31c7d209e3998731085a542a38dc29108fe1ccc39882611c7639b4216867d104d18662b2829108fe0b34399873104c21984ad286190e3638ec736842d104f195c31d471b853e11fc16682910aca1984ad2806904c2186438d84db0e661cc433288270296227432b863b085a11d244ece01201e39f43448889111e435c3b891c70c36397c1c88d3a904f0a4439985d107be171c2df82611ba637bc6f1842d0cae44ca30cc29f0c321c6e6f98e1d1b9e383c332814b1c5e1a2444787710c3634ac2b78ca68c33198430c8035092610ec40e90d70ee622243448dff1bbe38ec0a58081012607ac0ef8e5d258e34e22b2c06918650a46034829118650e462b28ca685271a840018880852335bc14f86890e3611fc1c895a50cf60a4c14887330e621974215914b053e354433388872262226c2a1888f0ee2227441391cf1afd22762638d76904f01846108031113a209c04981d903a605cc9bc846b1a05209e09b813f104e35ac23581f91a05227644e806b1cd211ac72c4c218122023c0ec81e503be04dc09f8827113b34d42358d32904f) (ReplayFast.packedGroup 6 0x12e206fc0690406037c2338c41052213bc1588465097331842df872f0b9a14dc628851509710dde3a48bac81bf001431f800b189a037c86b88890d0219946d792151c950a4e6b2800500160a4c1bb82030e6a391a1bbc00b010a37dc163837708ed0a4e05c8d65000a18fc03482930406139473f85411b7e19a425f84651cc50d1e159834689cb1ccc39786750d9e0ca414884e5058a4992272cd4b068f017c02b42939aca02141608069079e0f5c39784ef0c7902e605c8d50840701a4398865b2576080a05ccd65040a119c6b282050cc6001431f8069052631241628685110e21fc05c83330ac10a4e6b282050cc6001431f8069124e0a4c612944718c2206c03483470af2000442f854118790d1e2328c50852718fc49386630d3e01a416291e91112435c14994471af212fc2328d6a852701a41ee83cf06464c4c6518c89260e31aa102c00b1ac1037e0058e0f0b7e173420f8e47191233fc14984710a6d00160058069040a383c71f8657000a0d1c626400580d209146458e3b1ba60b140a2800523d21b44721402da28a5642002c64300d20914645803b1112223c86b87770ee200b421e8ca5011e0bdc28681d9000a017406f8d2f044e061ca228cfe840b01a4399873104c210b41028e1d1cda091432b8c97104e18ec6ef803b1b6e198433a8e71066610d4261c46718a910d6155814500be4a04ac84205885a01a439987310b7e1cbc2e68261040a19d431d86570cb6388473e846508ce13bc72f85370a2a10d425ccbad0e922eaa1efd1930af10816130820507be209c32b846708690f7e6a882b1855a352a102c3df040a0ac473d84e700d50ac633191e91112435c01682b1006a119c62c42b1805a01a425c827d0cb639f42bc82b08903120469d44b9808e119425c402d80d24e64035802d10f10f7e1308e211c4a373c32b88271b56227c02f84671891081621680690e6617441ef85c70b7e098410295a323d2091432b8c9f104e44cc01d8dbf1d0631bc3da8e7e840b10b403487330ba20f7c2e385bf04c208146f182450cae31fc4139133007636942328c6f0e45081644490d700d2081473d8245193e00ec2328e63243e15e426144b980d2397c62c921f097e12e2102c663085a1ccc2e8873107be171c2df8261040a19e489993710cb639f42338c59097e0ac62328e5e840b222c3ee82f700d20f741eb872f05220d5c1028dc706662e543a58372852301a42a0420587ba0f5c1ab80691a961cbc199873b1729080e390871a80d71cccab5400b8016080c0358e51040a01a41228dd7058a313c023829080d71e2c03484e5092612540358c331cd901ae570878b09ca125403482b100d60914451406b95c21e2c272849500d51396570806909ca19341228c9709920ac4633464d89ca2b84101800b08a601a43268ddf192e132466b88bb1b6e0aac1548c55103237fa326cae109ca01ae10182b10992199c0348cdb185e330433b82c5058630a46619215257a3394658924f00d50ac6101800b08a601a445d864d0562369416282c3187a20646d342b18406002c229806905660ab41588c411b962066037815910a23dba326cc7f055a31ea272c2050f16132401d8ae100d2195c5d08ddf0292139466b88bb1b6d13963c58203001611fc03485bf0e5e173415582a918aa37fc20f85650c9a39cc29f8d090876146c40c8c0f107e1d242724c2f99ae33041568cbc95c31e2c03484c715c239ec1228c9f1ce22e86333903695c31a7c00586d68f171e2c70e4851840e11ca3c5c00b1c2a080c03484c70992389466388bb0f15080e6ad82030d3e081600586dc8407080c0058069079e0f5c39782051ca2199c89185170a36393472b872110a1186672f824515c108161028203001611fc2d08c2f0c322e847368c8380d230ce1228c96974301a424a8ba10a3639ca30cc203185e37c44578619185930be390837780d20f3c1eb872f10a1080e0348377257617342df82030b4214da616c0691cfa0914651464d8c8619347394c1f8d42421a4c4c03b0edd214620b85a70439080e1bb800b08a611cc23a820310a1228e2648c6690a3014403485bf260e06940d38c79289d205e27b9277278508160058204902b1bec68846879a1609146354377801611fc68183770016114c034827f008e11d21bbc0690b7e173432b865b1a16344429f84930df62e82102c45308e5002e0348731040a15f4005865b25761c6a005cd6f0cce002c10284532b3e2054343888710fe44c48178d2b1c5215f42e685bf0a6e01a423b804706ee33ec40b83811be5205e1ee83d7102e49740ae8cb4902b08142be85cd0b7e14dc6b786670016114c034881508ee011c149885123c62224443920b21ae44c42bc902f007633a4635815f24b921463338850902b20541024851a416344240ac57d0e59002e102857d08a6002c23b471ba5421c0221acc59058a378a005c06900164aec20f8d6f0e3610d467b82c319e91c6e005841f0e3635ba21ac2051ade199c193400b801635ba1bbc071008e01a41e785bf03ea3dbc892815f0479002e102857d0b9a16fc29b804700d20f741eb86672b3e002c7148435205e35041bb88171b860ab46f5437780160dda21ac82121ae3264688829306ef10d4703429380d21594149865706ee4c1a005d59f0cce0814acd800b102a21446d382c31b49))) (q (ReplayFast.packedGroup 6 0x10c4a89481981be061448c453f8bbe14fa3eec40b27ad1d562f093a8899713c426540df8b56037a37bd03120420aac75d46f3984e1a862058d928c331a944d144c385a2025220ad21508ed037e210933f082a1ed44eb842d085610c401285c708ee130c47189c101be34c429c892f290208040fa80d70e563b7c3a48eeb1dde153430c40df885a108499f842b08ee189431b89c70e021bec06f914e8a27521c41a879289f31a9498b44218f6a18942168637085610c42108d310e9e1c044f7914f0df611dc06fc20101be4012210c4e50f6a10b4215874f1282261c2e3847708e6130c478808509b6279444c837101ae41f220ac5170f6a275c3ee892f0bc2270447184e30bbe271c21585e908fa108440c8231082a18347ae8fef1ace144c43844158f6a10544eb44218f6a275c3ee892f0bbe271c21084158afe273c20a874913b910863ee892f0bbe17844e087b513ae17a423e89c711961834439882b108622b4379842109321cda210c42d084210ac839849b0a3a41c433386a30d4213e43aa46f38f6a275c3ee892f0bd21834439882b10e217844e0847d0bbe271c465842d084210ac37b86f3103641cc24d90710cce307c340481b8a22359c4004819885631c42168819010a11da40cc7dd125e17844e0847d0f6a275c2f484e30bbe271c40c814f0efe1e043c18801105621dc24e850f0c1920662dc810d022e04544d785c112ad1f763da89d7085a10ac23b84730986021426d84f11382238c06b88990f321e0c0a78117022a26bc3a48957184e27723dac4ef0c291e2e380872c8ef70454785477785720a84829477388064b1239dc401226d192e325912c8e370c1419e4697880e4f5a343c5b920f5191e0148017085610c432381a68c9b06c40db89608c8f14dc2ef81a08c7b0f8c8a8461993ba1c444e744158c0210522e3c42d085616ac05884768b83101c8484555898e4042289c5131001145e216842b09e211ca20ac42d08621052272c42d085602d423b44cb885a10aca1544c389ce366a25fc0431b7112e63218554864f1994193448182be499a23fc6930d2e0d6a1c8c18b030a2c1a1a3d131246d0b060fd9226857b3ec47e882b71d590aa61f29322852717fc30842759fa23ab409f8f22840b19244c4420384063e0c2a78ff8840715342a58f8e81bf037c7ac85151ec5037e28c85171fe101ae2648f2a80d30ae401682bd20ad00b683782b520cd002e2a1813724490016002806924c5001600284db01be0214102800b0cfa0204870859908f5002e005820501be0014016863f00d6373c6d5805f068e217c1948cdf1c4901ae002800b01be00b461090d7111231a46a5402d9c3a377c6db80350c92124c0a5802d0875002e06f800500d6388473680350c86002c6dd8de302930acc334814b1995002e03582610e621ccc102842d001639ec33a863b0cb639f406f8e21006a39b400280691176080c6f18cdb0296016c047876d0ee2435c44791c70f6a397c807871f1139002e005806b84ea081421680df000a136c23f80690e620984122865700d64dc441386750292125464b8c9f18fe31ec32185c0829309841028657104e037c70e81491b9e36ac02f889e84eb081400284db08fe01a41ee83d704c209d471081490cae1ae44138dcf04060d5c6d58333171d09d6102842d01be001426d847f0e62098401a82751cda195c03593711906209c6ef86610cea36dc7388333086909d606f8035010a081400284db08f6190c895881d21ae1dcc444820304ea479c15442758c86080c13a92d11b7509d6101820501be0984413865b1cfa1ed4807871f0722120470042038406081406f82611bbe378c159865704e9080e102842d01be001426d847f0e62098416282ab1cda36dc035867d26e1037e102800500d20984149820301be316462482450cae0aa461288271882198c6cb8c3c81bf037c0a48d73055310b400280690e661cc413082450cae209c31d86610cea327c6f38d971b7d052621687330e6209847108e250cae19d431d40df800a136c23f806904c2037c71082450cae01ac64388271b9e0bdc6d582ad02920ccc8a140df8cc60014034864308d21a0444490d721aa0aa490f80df185a4aec34342a980d217442e385bf0b9a186206fc663000a190c340888921ae435403a8047085a136c23f806904c215e400080df048a195c4138c7f246631ea06fc3cf0b7e326c06f84cb19b5080e149842d000a136c23f80690e660f7439883d70b7e17341308e6d1c3a31541228657192e209c31d8ddf092a36dc33a81491ce20d5c1998a5d171e11a422c80b1055239745f38ac51bfe1604101853717c90a4e002869f0523136c36e40b98172191a06fc159017e457405b802b032641ea05cd0d7111240fa005c6b9280200160058d65017200142618e3a800b02e40058e3b0172001470e80351aca01a406f85411bfe377c7388db70cda0ccc453846503d6397206fcd650172037c6ef80051ce2387410182911ce636dc02f91ab0f6e119467840df9bbe0aac1488db6800b02e46b28005085a1ccc39882610cea18ec32d87351ce502e66b2800500161ccc397863f0172037c7078e2508ce19d462486cf06520d1c1488daa81bf02e46b2829301bd0ac6038877a81bf002c06f8d6100d21ccc3988261085a119c62e86750c760b0432d846509de) (q (ReplayFast.packedGroup 6 0x3a52488c74911ea0d9c4de41878e92263a016c4e7122201a4312842d002e10ac49789311b3616ac23a857d0b42248c04286dd0d6609f47d78749128a263c4f9802d0746061a498c0690c2e2462497c069123218cc31682a90d9d248e3a4891c8aa70c142a945c1824a1702488c91121c924663a4874f13b9244634f84db00d21d246cd85990b5616844fd891d18be27ca486c00507ba0f3c18f490b9f7e0932482c3d127f52406092924491ff06c40898f0a91f310149cf48eb86d23c6a472d0270c19061e621818723f1206e302950d2b1d01a63a780688b8f032465745178812206a0e7c4f1016205a2034c1cf09e201a2217c6b909a50a66205835c80d30a64202835d039e4cfc86d842f0c5a189400f801700d20ee404a827f0a2e1c7c4b88dc10b8d01a620e8298805b01a401645c7928e248c47f898107ee560214cc29912ae102c3028257039e00a400f85c72a19193635c84d68533366c1208299139e15f42f4842f0c331834297c8712116341a272c81922290a662ce852e839f18b400f80250c9a073c30c812d11ca13944a388eb05322544474c367022e37b2272c01f004a04b408a801f11d610149cd91c51e360f94474943f09c923ae365887b21ee0d62474c36d06ce264a272c4e512dd239630c85e9004a007c09681cf0c9a255c217897711ca26bc365862d003e02541ac48e5822a0d9c88a83fb2116286c4388085112a15f430644e5924625cc06a811706c63b6a0e7c64d0c2e00a400f802509ca242c4728957025a045429781cf1e1606cc4e748e58052007c0128605184e102ca8694828c33009430c48e3822e521a466c18b2b25193632688e2904f1834868932a8c9b185c99f801f002e02dc44a840506ba233401485a111d2107438f8721034e074c4b8818b0df619347a748198f3e1832217c42d0856136c40c842f121a10141ae84e111d611cc2d585a111ca23a49e78c5e89970fecac0442f903210bc31686250052007c00b88f9125e209c0ec81850752132c0d0809512ee09fc1df8f6a91f310bc26d842d0856101448085c711f20d74872893908e61a7c2d08c5f1269240626d933f12024cac0c2879708ba10b4215847508e602142be83a903e524062178625085a00a400b842b0342132c87286db04fe23fc23986b30d9616844808905122209ac1af94ee921b138447148e589c22332413c90b09c2171c471481989b6206420284dd09c2239441384cb121a436c4bd89311232266c4a0c3af04d652a248cc40509b6138447290db1262209c48685e928f6256c478d32b1197550c3c94827a1b6005c01280b127363a1240cc4dd1381202e88a847d0232137499a46f387f653aa323c5df0b2614da31bc0f302cd186630286f289470fbc209443184d60dac8114421a8ba4d5429040df81be10c44788421130e2464045801f002e02dc30c89d706e20ec440c84a30826202c22e81f30afa2252218c4210c32275c251863701be2464323845d1016104c21894168c8f2064216842b09e211d48ee84728c6f108430c8df513ad10c64c386330c5a189431b836b06ca37e485389b6884318644eb8819085610c421084a301be24641d9841310121e143f2822b1282191c2ef85a10a6e1bc41c446479032189401480170c6e27bc38081a70df63dda297c42d0052007c21886010e2207342bd44a387de0fcc1f889b71406309c4b3442188420bdc14f861913ae2064014801701be262428688270a5e0684a9d88f106d2191c25189b68a5f10ac64e8f5889471bc4134850d05ee0a7c2168029003e005c215802507ce42142ef823d19c2278483d80c90d3e14bc39b88b3193a20bc23984db0945209e30c89d70842232c4788369136e0baca0b8c270812209a323c42b0c8e168429e46478b42191a4c4c8190c4a00a400b863713de1c040d389618df63d8a465c0df084218644eb89190766232ca548940919700a400b83e712c1108630c89d7134610841b784cb11e1108600b8625050220647aa8fa708423f242158fcb0ca210b47e6829f0052005c1de8fd327ce45fa210c61913ae189431b83b306fe24647ec84210e0122761b084bb85c204646f2442f885e10ac2f084ed01ea12ea428c3a91e211866428894107ca18cc31686250052005c31b86170c3237e444e933f11962586079953b034e08da465c8f1130e18b400f8017123202dc0458ea505420254751489d8c5a18cc31b86250c3237e400b861704fe261c4288941003e232c63a953b1232227447848cb8c4a18dc4f78701114f1bec7db46198c2e261c42889410c661894014801f002e009417b828104d63e9c1b688f126fa278435b86191f69227605b808b1d4110862d2842089cb16ac2724851883a089c014801710a20eec0d04851883a0e8c42889b7103218b400f889d070a0ee44c38299050a3db4451c2b91ee1227620e8851136e189400b87eb21060ee413f889d07ea0b7ca57489d913a0f8c40c93270639227620e88510772227244fd4710709227631280170502268c4db862d003e261c14c888b84d621e61af8285202921463128017269610744d182810776089c40c8029002e06847a8826b0772261a413c01f004a04b440dc6cb06b5206640c80df1232206c41348199032250241fc5f7043213dc6869568903705f42d0881a904f062c4f7481d8bc203d411f481b8856) (ReplayFast.packedGroup 6 0x272c4ba948b07460ef448381b719b5337e0c28c6699171024645461d8df21bd430e4cdb830a160c6334cd989de1b7266bc3ed286e4f32669c1cd193524f68c3874f1279333e130912e99971e14995430986123bc4183c3071dca0c147734cc784c6098496c4cc38bda446a4dcc361082525b6110896c934b06b42ad499f8e3e25c24b6c72f081642b21c8c391080a461c4b689a50e92267a4b6c97d072210042028cc3137225b44c54cc3a30e0e442008cc30e9226ca661c96d230e25f43a4898292db098c130888a8eeb0d7c3ba49218d82046484448fd8bda39d23adc2e125551bde2738d6c87230e441e7841a87230e4437b841d267e1a7c1dc86dd002a00743ad46f78722106c20e83e507724cfc47e86f712d923f6131826119811bde01380150342098449088fd030a3d541828f50854b0a9437b48f591ea3ada1c8c037072242b24bfd01b055a40ea1c8c39104c2098c897439187ca25f44b68921002a009c130918713064cfc0d088fd072206142d08f551ea23d847ae83032ac6160ca2585dd28de25fa4bec3b929150a967e282a51d6525861dc872c8723189c31c870112fa0e444b049c3920e189c00a80270c721c040d389c303162582660cfa527e63f041528fb2997b0ef4a454c29877a30a265ac70729a132c627786da995751441154ca78e0e52e2011c01d0046309c0974ca3a11638d2641c6fb190530be2f981b3185d327e1da935a8407080c7fa90070aae3e1a64dc60128f9325e08b8115129d324e1b78ee6991f0fc4a1c413386c604ca645c6cb06ad0c261838fb506063f52183c309060e3e9a644cfa91f7a0a847e44c87874a5342641c3a529091d1e365874698ff275c9224c7b81b2035c58c4c7780324fea638c4dd146931be570847298d70d6ca0a89d680330064007810298cf45041154c4f8032003c62745138a262262630ce230f2531766b484e1228d3166203812504a51a8630286a08d9b1c3c366957e98a311f426f8783105e1d940a7849d09aa0214219845308ed17f62d485fc989f17fc4f2812104a931369ea8154802f047400b4c4ba12249b44e74c498a0e07242ba47158e2e1c5431d4c4581aa4bcc9e64c3d8afe13dc30692010a41253629d894d0a6d30ce2ff9075002e095a617c3f1185b4f141254c29815e084a612d577222917f62ed85fc8843063c2104c21908a1e8a189c313062e0f82055c0ab013e00aa60fc2ab23552f9633386430d012eb605f804b002d2ea61639296974342445c7c3c704792c1e34986b68ba7016c2e94ae18d2619d431d4aaf8dca149c3804a5d8e5e102c8524a5189ee179c2ad4a03822a11f426f86a693f717b4aac860c93e7056c8b746958d2a03042444017802e424a4f7c0171c4d27a600b944c93cb005c80c49e1802e53724eec01729bd275e00b8e0c85e7005c17947df802e1f7a4e7c01718951f8600b87e0938f005c9b849c1802e33624dec01719cd26de00b93e4935f005c87449a9802e4fc24d1c01721d5039600b80e49337005c9b74993802e43624c7c01722a9224600b914a8c77005c31d402b802e00aa15dc66900be0aec019889107520242448c6451121262630087110e7d261e0a592ae887305cc0fa80450871163e022807102e6074c2c781a692d700144b58d8b18fe0c246f1458b80c2162a4c0c0051b1525eea69880892ef293408a8b4e92e7199c929496f829629424b5c00512de25ac6cc496f860a0c0c64d46498c920104182941092d70c1c63b496785420adc61e495b802e0c8c18f80bf21d9255e135831092a3005c0739564928f005c076909c928b3e0475381db1ead24d649a89451756160c5d449458b0a16045d74935955e2acc2bf8ab092633a1c6018c070b022b52488cbd30b0a2b02319cc450c5a3abc1558fc08c5b0b141568ea281bf21144164017802e461c49a80de8c4b04940c3c40721cd01a630185c0804b131c7ff401f880242ca00bd33f0c2e24c406f8069030e005c312827f003e18cc05b862d004a43d449880df00d2244475b491d81e60c72464c4f10db500969a580248c6713c448e40258c66232431286b7004a1b52464c4e7123910ae464842b056a0ae4150904e885710ac15192b6927310143a049278c92249a498c4ef123b009436d49199f5e3afc76348f5856e0a8415c8ec28f6b3f542088fe688574104153905a84fb16a43da4025804a461c06f402d815e5302012c74904fa1b740348025123100a66c79568804b01a401689e909ba01a40168029085625144f4802501ba26a4a3d896b0bda4cfc478891c885b0614ac1442b8c66189400b83e521b61adc1e9841d01e60c741dc827e804b00b40348017004a2514215810928f625ac2f6822d267e1e4caa1891c885709f4776402980d200b44f4827d002e009447a84e3126a10ac11380d7020600a2215c40f00d210b421589310bda4cfc48e911b211621c4306857d08e500a6016827d00d227a447a84e3085a00a400f842b08e616ac2cc891d03a627ec0db8ee2926b01a448c493193ba251480f896a925f1c0ca7049238de222562d0872284fb01a448c86d1005a01a4319862d09e21b3c30b80690e9227a43128017004a061c44a83e307ca042413e89a9128a1a9406e826b1df12256034818711ea00a400f801722a20eec49180b7011622542d0859913e6069c4fd81d30316)))) (q (q (ReplayFast.packedGroup 6 0x31a44439131056619a4959852d200e34ac8178650804b3f6c7f482c7010a00240128ef3005e3f1c16d86690576347c7dc877125760a72017c02f00fe3fe40308cc51f7200f403c807d1e563e3c0ef80bc804b00241c7802500ff020403f438f810a3fa47e382db05763ee413092bb202619041c7959d1f1e2eb479540259ff23fa41638025007a01e403e8f2b1f1e04fc0ef843509a2401a012cff91fd2098c0129011058e021416e88bb1e5604fc26484351ffe11ac803403d9fb60b1403f8ff900c2199c13180090cba0d1c7f4803d1de600bc0a28779011e403c3b8888f247a404c19a86b3162500f67fc8667010a00f47c781df09a2401c23c84af0cde143495944d1858a199c004846b1a4e3ffc80788d525ed00f6162800900a605cc5d6802b1e5604fc21a90070a5a07e401e92b2886b3fe43338085001215f40f58479012612bc3b88335053b223c91e9012804b0b143338009004a401c0f59119110e223c8988771205e13446528f8f053a3caa1a3c2cd0ac90096235802480ff01fc7ed429d975a3bca03fc45f1ffe01fc23090070cfa0b144c382630012014c0f581e11fd23e3c0b98c7d00560a7487a89d727c501fe03f8333858a3f6a03fc45f1ffe1184803867d00120ccc7f48fdb130e07847c78c7d00fe0a7497590908667117c7ff8461200e07ac4c38fda83b702447dc403d99764492018c65d0ac900267ed900d03b63cac0048fb9006200f47fc83330a8611b47ff8435068e3f1c45d8554868f0ab41a34455883e3fa221ac29f059e3f1c1a3d01722990cce01e8ff9006200247dc865d00aa076c795900d04fe0a7c16982cf1fd23f1c1c786891f1e221c05982cf016a48947e3403d88c600c67b28eb5006200f41998ff908be3ad47e3805f201a0b141a343339d6a00f47e3805f201a0b147b2803106660d1e7ff814b25590cce80682c506663d94018900d08d637848034333a01a076c79580091f723d94018803d1f8e0ccc808863f0da2403a199c66900be0154199885f086a18fc779900f096e0c644f9403da01a0b147b28031068e403c31f84552022198c01e8ff90ef20184342814b111e3ffc3b8846b23ea401a01ed00d08aa40443318347201e18fc16280091f723d9422f86851ffe223c3b8803c88ab0d1c807900d058a00247dc81db1e563d9445d82cd1fd2079432882c50cce235422a434780123ee40ed8f2b201a3d941a3901111760b347f481e50da20b143244347a01a0b14953900d058a00247dc8f65007a3ffc22f846b1ff2401c03091f4807b0b140a584c701263fe40f2929f1fd100260ed8f2b201a3d9401e80390c8a0ae47e383471d6a192c80786550f622224883849100123bcc17b804f096e27cc5838fff1a6640423d8c0391f8e403415c87b08c9700e47e3900d057200f4325910711121ec6929866325d640421a3d00d05720d1c883888908c625cc7fc434785721244004864b1de60bdc80784b72339076e1a381db1f72403415c8f65007a016c2e98cc50f621db43b88ef3201e441c4478655096e002417b8b07254640423d8d00d03b63ee415c8f65007a192c3d887710ba519c600790f483b73d940ed8031068d076e0ed83479d6a118c7fc84c908da3ffa0edd00d1eca04fc05e81e503b63fa47c783471f8e21b43dc87712b210d1e166929f00fa02547fc8677068d02f616280bd0ca33fe422f8649930e3ffa05ec13f0ef2134426480bc868f134480840919fb600e60488eb500723fe41a384631fe50d1e32483471ffd19263248f2b01223ad41508c57201a49a47794649a27e40321a3c0911d6a00e42338ff8812340340488ff30ca200cc02f86690c92217c0a480bda01e40443688ffe812300cc01c8ff9201a191422f81491ffd00e6036900d0c8a02f475a8033029200e40488ffe817b40343388d351ffe05fc80680919de61914338806d054235ec69d8eb5006634fc43f886f0ac23cac194815b017e04bc03b8f8f068e02f40484d3f8c8a46fa69dc6450542490469cc87f24fa21b47954d358ce20a842648f2b201a19148bf817f110e49f47794d338cc6098c0a584c725361a147fc805d111e3e3c3b88bad01263d940f391fd0ac6401a697c667115e482c4438f6522620ac48178f8e9a57079c0f08f65175a3e3a326c10d0c992e3e12a82530b722e3a693c52d028105fe15c817e897b498c25e4d2387ea3a4a672c4e119c91bde2ee86f694a315fc5284313800a0c4a52ec60514b9347e02f91e499ab17b466a4c1f80be307a158c045056131263018c488e8f10243a347b383ee1eca34ac5f929390bce1e982f2895312a434a4d178d5a351a61bc0051b091d760028c36817b0a8405e425f84be1d72689c3f5257134461fc91d09a1f49b47014d0b87da4282401c5f1100534261d495249a0b0ff48bd4d0387ea39e2668c3fd212d00e601c8cd087bb0fdc8e142f387ba0bca38ac6010e2a1d0a67fc19b1ba933ee202835c802f46ec00b924492db0bac690490786c6336a47fc0f72291099e13282670e5e10141f048df91be241c4d5801d004e25b40e694bd11fe254a67bc40907c124761f3891c929f21fc2b04903929e240a67ac3f1298a341a678c703190d33a61d283889917098c1328c8a99cf13849484ce586c6045c840494f8362253a1acc6d106b1336e47e81131f7d0e5e1cb8f189397) (q (ReplayFast.packedGroup 6 0x2461d88c2280ff24f4495405780ae27fa035c3bd0e55018e4c18749131501860de8f0a80bf06cc3bd405d8bfe13ac05d40578e9e1d244ec405384e6338201fc1e303be3ab201cc4ff0b2615042b9403598da014429e402f8a82510a012d35f24061cfa005c6db0d261b72004c2db008e0b52001c16f00c60032000cfdb00063f1c02980011d6a00247f980350016223c3b885d31e5601e40178fff08ea11ec0a5867d004900be0018fc700a6000475a80091fe600d4005888f0ee2174c7958079201a222486b912b0916441c1318d7d1afe00bc102871b1de63ee405f815b22ae0134097840713ae4574082834907ce0f840bb817500631a1c12b402f89b6000c7e3805300023ad40048ff3006a002c44787710ba63cac03c900d1112435c8958691110e44c413186431af6403c27886d12022198c0178ff908ca401c8e38c9920263d943298031028a3bcc8ab8bad0d3500c6005888921ae00247f9900d0c8632647b2805300023ad401a888f0ee2174c795910700063f1c1318093175234ac7f48ef3068e2f247dc402f806a018444d808f099e133427b814525250096047805d21c2158c7c7400b80a61a24806400380123fcc029900d0c864b440008eb500123fcc01a900d0c8605247ff80031ff2119480380391f72098402f8053110e223c43f877110da4aa468f8f2b1a563bca001c0011d6a017c806866900123fcc01a80531af6114c3be84770006221c4478e77097221fc89887711f1e3fa4436889b011e07fc0058f2a8007403402980308003014c80680091fe63f6c0018fc700723ee40008fff08ce3fe401291e319421154809402580023ffc2338ff9201a000c7e386691fb6014c0048ff3110e00fc69c803b1de50006000900f1fb6000c7e380391f724034334805300123fcc81e8024800340340018fc70cd23f6c02980091fe6190c342959d1112221c79590d700de0814779927d02b202fc7fc84671ffe494400091b700ad000e7ed8053201a00247f98073000619843338ff908ce3ffc017900f0926154c7dc82cf012900be80680030cce3fe42338fff08d2401c331901100a600247f986930d12222486b910721aa3bcc0178fb90082324419e857909160bdc80986530d6d00be16782448007000c02980091fe6403432186852176122c01f8fff092640f48078ef3005e11a47fc84c91e5649548ce83191f7100be0048ff300a6403400186430d0a00fc7ff903d1de642ec246888921ae10f4883848b00e63f6c80384730a1e326433e8f65005e3ee419e843924aa0be47c78f2b1126050c03580b1016a090c516406b867a0bdc021924b2ab602cc2a0403f80123fcc80686431112435c21e850d110e44c42388467200e3fe464c902f1eca3e3c0fa843902e61e247dc400380a640340048ff3007601047798fb9059e0914807800309263ffc238846702be401c6978ff88007014c0048ff3201a190c01d8ef300823ee41678245201e1a1444490d7007e3d9495d90130006108c21b851519fa401c346846908e240447fc8fff117601aa029c07f00a63ad203fc3332019014e806807f00a6403c14f946680a70a7c80680091fe63f6c16282ad05720b0c75a8fc71f723fa40298ef301c2249c79588bb2021014e20f901300e640340048ff32436404433180911ff2119c23480531ffd0246806866300123fcc2638fff08e2120480381d903f614549028f8e80ff3ee415c8fda80a702e4803403d822e3232018c009259e3fca017c0091fe610ec2498495201e00960c88ef2801340340178ff900623ee40048825111e19143338680801300f40188fb9004a3ad42368fff08de401c0178ff90cce002481784c91f1e3cac158815900a500f60188fb9004a3ad42368fff08de401c0178ff90cce002401e8887226240bc2648f8f1e5602447e38263175a014e7ed817f1de500f614f80311f721914017917f1ff100c60128eb5001200c48098535066a2c4c95d9085016a0692018c02f1ff2199c0128eb508de401c0188f8f205e2094447920c8063009475a846d1ffe00bc7fc807100623f1c16780950cee1552018c0251d6a00240b981f5007a404c3208071005e3fe440f829f006100f629a8788805f00942318eb4804b403400480251f8e01fc7fc8667005e0cd4809805308d6401c01e8fb9057e17248f181eb03c2221c7f48f8f226201f44cc91ca807b0024017805308d6401c0128fc700fe3fe4333865d007a0d1c959807d1fd214343378f8e80a700bc0128fc700fe02140048fff08f2014c29692b31f7100be0128fc700fe3fe40178fff00a63ee401e807900d5014e0128fc700fe3fe44b78fda805f002423584af095a401c779900f005e3ee415f843f03b2078405e8f8e805f12ac257846b088611040128fc7010a0024029803d068e006c03e8211114a068a012c0090cd20acc012802f0eda1dac883913103b611040d4846b08be12bc25690071ff23bcc807902f04de3e3c3d98fb88353076c220802f0ed621fc2b08329010a0024029829d1f7231947ed908526ca21b40d49535241e3caa14ec02f0ee2223c15992e083b700bc3b8888f0566002419a8d55202500be01781da817b05cc0298441095e12ac4529124805f0acc004865d1fb6347c779802f088212bc6668fff03b24bda017c26100120644807863f1fb656747958bad1f1e) (ReplayFast.packedGroup 6 0x2e840e1863504c51cfe090811d00551c562f3864584321d3c38a455988ca15642f386450e7e086421384290ffa21cc30684db08d11cfe3228c750ab21a6c38dc74f12a91a6e0cd823b27d61a6a322c5590c8a178438d895d27d61d3c4e2889701d6098c8de866e8e371564341c5e70846109434184aa8c8b19142ac46278852109431346458432179c322471589562712369c4ab13d915668c3855911dd1a6e9dc83c901d63204131802b078e169488582528d23101c12182528ab3461c2ac85f10be6280433089648ab3461c2f0855913aa1d2c500866112ca086425589ed19fe2684346c36f19e912ae2118429084e1bec2554559a30e108c214842507ca31d483d89ed02fa1bec2928841109621343b4855b0ab20e4c1c445d3884610a421385d288cb119447b9187122e179c2148425084e1a343819541109e1ff410c88fb0e9e407c484468da30e245c21284290d1a550442785e70846109c3fe8e491c561184733468d8a861c1c48d8691035a0744205868c8d23461c48b85e70852109434d855b037a1a4234dc429084e213c3fe82190d2346f447d468da30e245c2f38429084a109c2ad855310a608643b288fb0c0a357c84886b9021a1362232c1b708c91a1e340895c8cdf1d244f846418e9223ca232c4650bce108c21286830aa518fe35284a0898f18141614465898e461c49f89ed08ca28043308965043217cc0d98552892b04bc3ec44658be2461c232849512c913462f883f90e0e06dc26883a9219911968c384650d0918d62e2843a8a5b048431a4465a30e119484289a126fa100c477852d10a61f4c1f2918722be0aa44c289b5022e0b8419f452d8be218fa232d1870bbe108c212842713c619bc477852d09be1d2c4ea88970192127441486411c2e382c2328e108cdf461c2f8953b13421a9433786858e962752337c5df084610a42128427112e48bc20180c901c612840978829024221344d282528a5b461c4f185df0846109c26f874b13aa225c91780c90a5a12744148d670c810b0e1f284030585131e263842308521a1432088410cdd1a1621184250d07359c6ae84611aad1a06201807f245d198e4219372898f131c3318943230e24fc263891f085210944b887032a82213c4218423085219be0c5851e8cc7461c2138663140225a42f3874f13b60f94201915f273626344d3951f04d6062c37d8d45102d198e330918712ca1d3ca8d89548cc3042c35c89710e0610a421284270bde156442987650ca33f5c26c464b835a46f206fc4230852109c06f4649a4c24e6a307c1ad021a183a322c1bd0aa5190621484270be2200231fc429084a06dc2ad463b8852109421385ef09a64f642ac449587fe125450246398ffa1e8468340df893a037c28f45a987f616a2256c429084a109c08a85f7095918462ed86108aa710a421285528c6b047409787548c5f05bc015844f0a71189e0de8d070356156a279c11509e5184e8de8d0f23e61e3a2ecc5f91001174e93b851e8b970ecc8ff932a8b53046427945798e0606dca3045618e0e00022aac69f0da5154e235884f0ab514d6459882f094101762ec805c8a2b17fc2ed861289e7109421385f721f60932263c5f3043210a421385810ffa131a268c429084a1c1c2af424b843210a421385b70f52092a24ac7a30ec61252267c50301d603ec03a802a898f213c24a44b98162082a257c48502dd12b6982886289574c944324495885210940d9855a8927180c9a4449181160ed40f9448d84e60b72240c77712fd0cfe1fa828506ce0cfa237d32b247252e2235c42708521ff2234c4410b4617740cd8d312426140c07580ab08f51156273847a88770a7492680c6856b064c14e42a385460ad4822421580da47048dc82148873036417083631f5a33e221bc3e704790a4e2d48292886b05649334015802a1c5200bc015002d0e4600a8bac871f005462740ab802a02aa1a3c01515c10cce00a8c6e8633005461942c7802a31fa161c01518950aee00a895a853b00544a3426f802a2542133c01513dd099600a89e884c700544f24261802a2782122c01513b9090e00a89d6840b00543ef41ff802a273a0eec0150fc1076e00a89c6835300544e041a3802a26f20bfc015136d05be00a89ae829300544d4412f802a268a072c01501c9046e00a8992820b005431d402b802a00aa05ec6f70b96507205cc23704720f1c03fc5b904ad018e36084ba80af228c7b34027854e3e72011c4f302d100561318ccf002900760ee81e71d39005600a8063230e25f400e8027197a206c02b4015817a018c00a8023198e01fc2ed84ef23b101fe4be807f020a322ca5e80b913561d3c4d940b99e3602e408c88d08173044c05c41059916235a03fc97d003a009c1f380b919160734a5e88df00fe04141b48c9712063c2a082c74f11d901fea5e801d004e07347bf8f1b0232240a011c06312fa461c02b401580c6185c03f8105017a461c00a802700ae068401181850e9e2452011c26100c6098c16b8c8b0c6a18bc31386391eaa3d447a98f5f0c8a19a43418889110e441c43f8491192a3b7478381590046046a082c0bd230e274c49589cb003a009c02b8711138625c466940e1816605aa05eccbd00c70994130918713061d3c4ba839107c60c7c34f803704ce018a05dc28503623c3205cc9530e9e258a049c26b2581))) (q (ReplayFast.packedGroup 6 0x1f7430084230852109c67d89c5137e25542f0821910021c4437d88410a4605f4a97907a8da7174c2be89e713b617849f590cb245e03ac0c980ab07764ec401545d38ba623e44fc857f13e11a1e63a874f08d226fa341c4f102d519be877823b27722364337894a8d0308ec9dc866f87920f1c07680e30e3511a627384688c6b1d5407a85e127d6064c31a45d3939a15fc4e2451f817e082c88580430055119628f93dd0332064c39f40c18c0613fc2ef821f08ca423c83d853904721bfc1e383cf08922abc12b80c102fd119630184ff032e067c1eb8cc902fe00ac22d849287af180c27f85df043e09548488ba102fe0f5c8f640df88ca1d2406f456387ce4d1228fc1c527ae4f7405c83d1078e048483d8f9b053912ae276816481bf119425580df230e27d428f85630ba625942fc933f122e086421484270c81174e1d18f168ac7461c4fa851f074a275228fd1870d0a461c28f89650bf208642b1891718ea1b4a2b1d1870a3e25942e989ed0316158a31fc801134220a431f45d3a6fe461c28f89650bf205f4ac945638bf208642e9451fa30e180c2b1817d0e96275463184030586245c12b89ed035a147c90e81ee8a3f108c214851e8ac7461c3428603084610943b984032b3202fc12b8267009e3fbc2b18fea8cc70e4412b44658956037c8c384650cc619bc4fa8cfb13a919be337951b139919be2148425084e18043888cfb275e26244b889ad0d7225542f4811904324b5426c4663a30e1d3c4fa829912ca198610c8601230e109421393af131226d435c85f702321916235883709b1189e1b4943a88cb037c25589f90c4e279c8c38a0108ca23cc27184230852109c33080c9093a20b4422874f13b619143c489f08cc3461c500866102fa56643bd4661a30e280423288f309c6108c21484270cc6126c41688450a3e19844f84663a30e280421184290d3e1a944d383e7086e42ac2ef89bb13e2147c420908b11fa25a480f877a88cb461c50084230852109c33789db08ca25a410c85ed10c6219441788450cc6225cacc85df02fa147c4f846638846109c06480f309421a944d34465a30e280421184290c06100c3b982c304ae49b408689f103920a7426e84652b32198c41b466fa30e1d3c500462781be27e42558627230e2804330c77b0c8b31d448d864512d2180c1614645a30e28042148427043217b4320c5b70c771ea488d462793e21bec4f884230852147442288b1279e1cda2adc6c7131112ae8c3893f095615663a7892c8957037c49b84ab19f6250a255d1870e9224fa232c425084e17a426a40df81be119448f9187127e179c2128749128646f44b881ad011235742a94465843206f406f9187127e179c2a940df88ca156433780df0956156c3a788e08ab71d3c4df84e30ab608644aa87490efa276c381810b0d7218ea2adc5e708d6485a255c0df230e27548c3874b140219842f7862712c9037e06f91870846109cacc80c9095623bc4f1855b0c1f137c24e455ba30e31d44f684230852156a255c0df2b3231d425586410c8a138430746498776354a307c5e70852109c30787b312b1183e91785b9084a109c34084030c1e4242322d5990192108c214842709c612742adc82d108a1e22255c5e70192108c2148425084e239c4ef84e3093a20a442688010ab608640d6868681bf108c214842702fa066c25587790c92032406f85e70c8a277c271849d1052200410c901f12b9191634180dfa30e27b44f184df01bd12ae0cd91870c8a27543a58a010cc212aa322c19b02fa179c32287b1084610a4212851f10822134aa087030efb1d3c3a4895512e2276a324c19b02fa461c3bc864913c6277c2f385d30432407c4ac4779a30e23bc320c8f90c8119261f2819b02fa461c21184290ef227b428f86fb108a22c49bd873713421a7c3244779912e16e421484270bce138c3bc877d0f670864472477d8e921eca3bcc40304ae07dc966466f8ab211943378c7521de08ec9dc83c9078e03b4071871b0192461c2118429084e1de44f18965134208642f986a5100220a42504779819210a421385e70efa08643b5c74f100220a438a471b99021cfc13182528cdf11942ac876b0e36064c0cc817d084610a4213866f0a3e2104423884b109a20bc3b487b9019203cc3bc89590c7e252a3bcc0f301c603248c3873f04c640d43be87150ef2278a3dcc193033205f48c387b912ca1e3c37d81f719d23c5c4ea47b9832606642128a51035a1e3c3a7874912aa1ece47c89688f1f1cfc5c7466fa30e27b44ae873f248a19ba38dd1870e3627b44ae878f2b321ec63a789c48f1f03b407187770ef91c6e8c3871b13c625943c780ed01c61de43bb89d48f1f461c2118429046e0f9c37d89a10a3a44d49bd4779a30e108c21380c901da038c07982631342316435289b5094233bc9db471b8ef2179c21484250efa1e3c427855b035a02e438d478f884610a442187898df614723bec0ed01c61c6c13191bd0e921dee3a789da8ef3108c2148425084e48bcacc85b9019203b407180f30eee252c4ac86a5094220a442695410e921c0caca89688eef098c340476d89ba18323b5c5f30c4d1c562118427132e18fc4df46d3a30e1b4a2acc465230e17842ac8c2b26fa03d43aa93eb032618d438a84ab92ca17bc4f6821909551c5638a871a8c6b08f41e3873f04a6) (q (ReplayFast.packedGroup 6 0x4cfc489442580fe085c212842702161ae423588370ca1108e870808900f61eea163c74f0355092e389870d020906ae8c3824b13aa06ac268424ba30e11a48c3824b13ea461c0d585d28497461c0d58a010bea0b1c03f82170852109c2db824b0f5246944b242c7a30e23bc8c38427085201fc10b82c710021e4c9e689a1084651ec4b24423884e10a48c3807f042e0b1c211863913e9108e8c38427085206ac500807f042e0b1c40087930846245c2db87a918c651ac4b24423a65601fa163d187035617d4500424ba30e06ac500807f042e1094213877300d204344da85f50d8219120d5d1870496102c30287430e8a1c0c38886b9035627d2125d18712ca461c16389d507e201fc10b8429084e17dc3fe824b0f4244544da8409230e0d740de89f4858f01fc10b91870852109c67d89f508460b1c4b24469a67e245a211d18719f627d408589710d721c0c0d5c07f042e10a421284270bde218c0d58765035a390426c41ab80fe085c2148425084e47c206fc8ad26f501fe2138429230e06ac03f89650432037c4fa82c78be618e206fd187035601fc4b280df122e19848c381ab267e1a1206fc1ab230e01fc4b282c713da461c211842903161bec29188410cc2086421484270bb101fe8c381ab058e27b449f807f0942275406f8239245a08dc2dc89e3078e0f9c84889a1021a1a9423486fb0e6e036445588ef0f9a17044da83ef06c21d2c17083451a32280206fd187035612844ea80df081613463a58a0081bf461c0d584a113aa037c2be874b0abe280430291bd12e2081493681730376472c0e98089229e196423b44a18356461c80f893e80ff461c0d582c713da24fc06f807f0942275420184cf13ea16049cf8916899f100c30186630ee512868c381ab00fe05f416389ed084610a437d852326ce33a203fd187035624fc03f89e30bc21d54917907b11de27541e384d080ff06ac8c3893f01920b1c4f680df0afa12842dd85b908d2268407c80e9099e2754279891704c601fc12a83d102f6147a279d18703560b1c4f680df0b021822267d187035624fc07480f901be099c3bb89f50b02245a234c423084e11a2250c1ab230e24fc211842720f60f9c4d084698df61a9429a937a858f461c0d5893f0846109c2ef82c708d2259491789d5099e23bca9d82390eaa268406489e30d4a12843a5883314021f2c48093b71369133e8c381ab127e177c163846912ca48bc4ea84cf122e08ec1e393b909a304dc8c3874b1402309c9fc44cfa30e06ac49f85df058e11a44b2922f13aa133c4fa85ef09a21d2c2ac8a0089a3461c1f983ef1402309c4da44cfa30e06ac49f85df058e11a44b2922f0abe2752256c3e701e608fa234c2190356461c49f85f708d2133c48b84ad277218fc47744cf8356461c21482190bee11a44f1863b129111a616381ab230e24fc234875511dd11a60d59187127e133c2348916899f06ac8c382c7127e37544d085df09a227541f284f3099e08fa279c3f709e5133e1639187035624fc06f857d09b61104a0e847b099e11ca268c3b3191d0b1e0d59187127e037c21184250336245c16386e509a228049228965043217dc31f88ef022a3c7c22084ad8432461c4f184df095918fe0649187035624fc2118429084e03d4079863f13c51b96117839103fe01ec0378f8303c23aa2268d187035613444b285f5127e066c48b8425084e06c43a589d5055226d408c86c10d2a426426c44d1a30e06ac49f82c70336245c06f857d09a2131e117819f07ae0e440ff807b09250b1e8c381ab127e177c163889713a90b1e8c381ab127e067c0cb84c707e60fc41f78a0112ca0b1c4da46098abe27d2268c4d113e9096e301817f04b5131e0d59187098e27d430489650e9619863308a008c1306ac2afd1870e960a6450044c78356461c49f819b122e17bc26389650abe174e2688a008abf17bc2acc429084a25c438181b7219e52e2263c1b3049506ae06f86090ba6131c2be8559126e15fc49987490e9e250c49683bb2b0a1cac37f81ab040a247a2acc4c70ab106ae21484250e0606f468381ab0abd1b4e395826121c9190622084548ba7131c06f88f70b0624dc2acc749128633ec2ac45a98dca041207dc0eb01f600aa263c0df0e92174c26385a90c8216142c189f119f627aa320c91b121e33ec2bf89128b53131c2d4874f121116a62c287b0898f15f43a786090c16131c48489db0b062734060860112aa4ebc2d489ac898f131ca8d891a898f15f421484270b06131c3438cfb0c82257a343c429084e25a4320c2190c81131e26380c113f119be47d858312bd005e20580168ba7174c06f87490d0e1c5437886d30916108c21390ef18ea4ee406487470ed622cc41784a1093a1a94271866e8ed71d3c9bd89968e8f10a421382190bda1daa38ac687091615f421484270da643bc63a819b27723a2c29e80c90e9e273438a89db0bce20a44008447043208144aa46d393e223e43d845d381be1d24286874f0ba61b4c3a3958513b51b4e06f87490a1a1d3c2e9857d0da61d1c4ed8c63077625a410685ed035a0fdc12547478852109c30087dd11f21c444aa82190bda1ff43d087470ef344544d646d38de21a1c24584230852109c0be83350a46355c420860910011a1e343874f0da51c6e36181dc8da7174c36987dd0e3617b467d89548e37) (ReplayFast.packedGroup 6 0x1fbc1858bd507c610641d189710e06309c5f9840322be4d1c5d7430ba6561e643e387930f9a03541b182e1029a0d0c185808501160a0c13482d7175d09b60d78c1d04da04cc20b901f1671105e57380bb26561e64417841707c60bac31e83a3295209a418f831d0d3e1acc06488671821105e5738bd5083a0ee44a08bae84db04cc0d78bf304da2b9c20180bb27362f54170836307ca100c8af8f17175e0e8c045826b050a0b2468887bc84db100c05d8ae716724cac3cb87e708ba1e4c3f787cd030a4b7c5ea947f083a2ebc1d18491268e15f44978388835f04cc0d78c270ef206bc099901f0e9209b20dac5a103690b2e1b6958c84db02ec270840316764cac3cc882f017617a4413857d0b0a30640da8c1301ae353c628886717ae043434f947f22d21cec86286c9003202520dac4e708821b6c3648d74835f04cc0d780bb203e06d4564901f151e042c35c86052b2a1c3c86185e919ca045c55e851303b6439456d41b581761384102810b0d861814aca870f036a2c7c1d485e9294652a44138bed04d215f413284471aea1b4432f41b58176100c442810b040a1ae430295950e06430c13682cb07c606d41dc82db277e533c39684710db90b2e10b80bb0e1e1c0c8af81b503b610641d183f526561e4c74094a8836b339408b8b87075206d2136c3f50752045c0da8b09296e0ee458a836305c24b8a0dac08b06ce4d1c0aa87670fed06be09987790f120f8c05d840328fe407c20b83a30e9201fc4fb8bf516762ec410b932b030a022c1b383f5050a1e4c3cc8797247652a43fc87ef0f821f9c0da81af04da0b9c174839b05960e243af86650c391e2680f80bb0e922fd459d8ce517ad155635c85548abf1c649df4133817604cc2af8ae7180e2de43c487b917e617969d785e510f51ee657383b316f2189e1f886268f13301c372c74b1839157e3a781330dca1ee42af87888cf7102436590b310f619ec38581db1a291eee2f6954310e1157e2f6855f15a51ee609985168f67099468046e58f1202ec3d9874f17be23f484588710f421e143d281130ef617b499586e5210a2fec271860d0afa3a1c2ef8437019231423d9c0bb04321d3c5e18bdf0f630b8447e83fb25711e263a78b688efb044c1b48e608ef71d3c569477786de54fa372c74f164d145e3a4874f181104ce0998ae716f2145c37286cb217a55fc2f2c5e50ab11b9660e86e505522ce2372cb790bf20ffc57381851c26560a28bc0bb17e6145c60e86e52a0e2f52372cbf301760d8c9478b788a2f2de41fd86e51b2904ce0998517080219be365957f238a10741e5935d06ae0ee487b45178a2e02ec33781328ee70db4a74466f8ef20aa49a585ed0e922f5c59d88cb2799145e0998aa10e8e100405d86cb2a0e55fc8e28b55055210741e58af90a2e4d741ab944101aa04b489c8dad030a00448a98edc826702ec337950702662a845648abd07f60d8c66a8ce518ba2b6c9c88a8e826719bca8d81312a0e02ec3bb950701761dcc0998b1f01aa138408a8ed91e42139c0834773962a1dcc5dc477795f22d7c6728b548cdf02ec3a387770e9219ba3bbc7770ef31d2457447778e8e1d245fa8b3b0ee723f43b5cccb0f411d1e3a48b7a8d0b06c44fd466f817619bc5648ae902261014a7f813115624884394466f8bda02ec3378bf5080a53fc0988b9103a24884270811501160fdc0d88f0d14360ab478a466f817623f433783e503a21a141fd80bb022623f410c813103623c3c1b38bb108320e8c328468789c21c52342c3e5211621c43d187f30bda52948af83b907a6348460984e30c1a15f4395870307b919be05d866f157a2b2457482e111fa044ca7f87a50d0e2ac2337c3e5017619bc5fa94ff02621a140e8811524fd19be05d88fd03a21d1c05d866f022604c493f4747843252945eb82e11a251ca61b38dec8e2b044c1fd808b06ce286a372c7a30fe62de410c8ae703a2384c1d4865107323e6414283b9175d1a1e3e9833e8d0b19bc5dc836d172119be1b18367170d198e9ce829500fa40d2330d16b0e5119463d087a30ea61fcca6d464583a23dfa05dd187017518fe0a486dc8c7704647854639a7ea063c13583a728a917ae2f584dd0ba711f488a81190d824cd205dca7d0e921d3c53f8a6b0176541c52a40bb94fa1d2453f874f14d617a405d8a27042e174c613820514c20fd417087f90f264caca2e8a1314ee0eec2d2945e8ba729f43a48a7f0e9e29ac2f480bb144e13e45388a390c1229841fd85d28c131b2c43d870f0e1617660a486d48ba728e410b8428817710141f288f9203e457c5098a39148e174c53081310232074491080ba8ba7407c51c88f91426157e43d85598e06154ea6a911a8527176c149417782ee01f40e945358d661b72279c6b321c913461f084a185d61024365887b21665104375867b03b642aa235c21908d30fec214d115084f534c3d0403584f24c4c01a4425aa3e3e9a211c19728390b1e1428398835719e4211407f80fe10941638427267e246c0d58429077226344a0947b134d06ae0d589690bda1a1a214c41d058d109e3a481aa858f109416381ab0e92276a212c1ab0bd20b1c212807f042e10a421385b70f5211a467d835d12aa10243bc446980fe085c21384290b6e1ea42348d0712aa4cfc03f81ab042e23ec33781b70aa511a64af89cd2236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe143b4887c933309944cc47ed88fa04643f649aba7fa2db24d4cc051656310c56b49a78262268c79149a582623c844d1c115022e2d6a4d0c2ef0d3926662c987110e45265e22c828c932717a423e84dd09a926365b3945d15e5262e2c991a71287164c3898942930f18ac30f87130e021c8a4c2cbff11322caa4c1c16f0a7525fe11193c681b7036c5128185142125f688a8a5a92eb1cbc1758cf6928f0f9c281898f033208fa2bac59d0e220f9c87c85750e5607040fb894692b3166439149478a0608da2bac59d0e22180435a85750a0e2562496c92d0ae918c63188947233518c63158631233525ce34c80c509110b6616c92b308ed25be20586ab0d6200524b4c37b0c5602524b2c5030645258e2cc80c092bf1374507495d942e161453d495b87ce087c1f0903905d61b3a4acc503086d1ad62dd92708d5b1ad4356810492ab164c249412f890a04ba4a9d26308ed25461b8836717c5252e08b8be284ef09dc190494786f640e24a1c4ff04ca092c226958a834f072c0e4898f03920f9c0bf81a701d208fc2de80c6926f0bac49b46ef8a0a1bba49fc0210a0e4c4249ec0f904e20c8249bc3e723a524ce0748917838e245a281c0e90a0524be07c90aa8af7114c2bd492d87ce16ec283843720f603e40d3492b80a606a2493c603080e424412b81c90485247e2cd90f892371d245b64917838200aa48ac7491549244e2368536921f137453a49098382064c10648fb8b3623ea481c98f07c123ee01580ab2761131e1f385df0b2610dc263907a91ef03a406385bd086d23ce3a7874914dd23be2ce886d27ba07149418c49232201ec2dd802b017e10da476c59d038a0ef4473c0b5042123960d4835691c31c0c43d48df8036003c0d348d983ba1b1c49c421b808a086a298c5310921235e1b78c5c895f045c28940bd9c621bdc05e8101095d235668b81048a0703e401544238a06108a451c18b03dd1ba637481790a151ee604583b503e11dde8c48f568abf0ef4854872d0abe1caa372c28f013a5302054c3bd01510c2e8c3830a8d7f099436186d489a3517c0ee430b8d7e001c05d86e50616235c6038bc311aa1dda185c6e50616001c05d84d10f721d3c59c8b7907e244ec60886b30e96345460e44d18176228c6038bdf164e2da408983fb0262138489d8f2109ce2fea185c6e5000e02ec18584d111ae301c46ac8d50a2d235e1b7874f17a923563658bc316d221ec387870b0daa4ff40a487a117f622964158d4e89a30c2c10f86e505d60f9c45288d50e963074397840909a123563a788a58f720c2a38dc5a511410c2e00380bb0eee235c00380bb11461b94003830b0176301c5ef8b6906ce17b447e8b9b211621c428b83bd09c218342be872b21521c3c8b581db04e61c6c36a473b83b61b52372c007061602ec46a88a5184e1cec37248d58eee235446bcbb906d22f0a46ac8a3180e2f7c1b38b9b0a2e08141de88d1910a530a465c40705d60f9c43680310d22090c1319285212100c60df81930061229639d8c0691470da43a78bf291374efc396461b8c361e4a2b2c2eb07c6431418e86570aca498c29e4897850a4252003d187000d21be0ce820c800f02ec003886f112e2de41f894c51ad1225e43780070dca224e8de81ad28c22206381897090df1d3c003486d87ce543a432c3bb1e2d001e185933f000d208e1f287d587764542003cc07000e1f54304851690431e7c9fe47d5980e001c05d8bfb0e762da43dc8bc301b20fdc62e47b98f72301a003c6bf000d1d9e92f87a08d7f4cfc1854665852e18ac30f87012529001e05d8bdf000e4a3c5b44007800e0c2c05d8c0717be17a427081170d7e2f0c170851702161ae41fa86648eaf16d497246bf97be045c27085e90a2e25c408582050e06221435c83f5210a2c9c35f83a3077a2e6c142933a8d7f530c5cd828506861f3c3ea878510921d9c115860d02aa05f42be8085042513ee73a80cda3924f32061cb1f050a2c22003c30b267e076405d8c0713922f7c5fd84e301862da410c85ed11fa0fec0898cdb0f4a422c3d48a1b000e034c066876510e2183423e94871292135435f889b1042208c3ab910309f61622061cc0701762f7c6ee8bc310ca030c593486589c6035c08b87e0818708841f3851712e21cbc2058605248a46f46c9870b037e030ca80485fa2ea219a429cd950f4a1d94a05484fa962203203fc0d70fc1000e03f80028c3b01fc30e425f80fe097a3afc07f0ebd003603f800c909701fc440475780fe1d5a384c07f0e11211e9d38d4e8c7f430c31f482d8b4e1cb2412c6fb0e6d207e38f841c903744545ef481786c60b8467c47e1a0fe08b233cc1b11e150d167df8c848617461c09941af88e619e46ba4133826606bc1858c07068a1d2c6138c1c8fbf021420bc4410b4211521a2c30b15ce06bc60380bb07662fcc1f78369082620243c2834526562ce21a2c30b035e301c57380bb17e60fbc1d983690826201c3e68133022e1d2c60e8205021625c435c8703082e0d146918bd505be2ebc1f386b121611f063598e308f7b0fd4a5c47b98cf6145a3c4c24328611cee61385168ccb0d149cb87cf0b6a1d4a20bc36907de0b846768c34861706bc0998517184e46f4205860523e6364a136c1db19c106be09980bb035e2b9c1368605217a407c61386b916722fcc08b932b0f26) (ReplayFast.packedGroup 6 0x27cc10d89a905321d2459584f9178d27ce14c89f18e922f8a10dc9eb043626a614c85a88437069c30189a90afa161414c89ed09e2086a4f6c749180926a623e85e90c06183443888b9106a0a644d484ff0b2627b459585e9104d27be34f89e893db0ff4360873d09a61c0c9b649a9853217a430688730f0a1d244d449eb85321d2456b49e989e21b724f3c17f04ad0f5e2ef860307ae03b45d049e593ca30142ef87d91742067c0cb873e93cb0ea41fa86fb0316278c1c482df05c21f9c5e388b107ce4cb439b49e38df60ea40c585b293c3137453349df828a3a9a4eccc6508ed01360d3934b0099275e7bc93fa930b00dc4c283cc876f02d41db409b874e3cd2026c1a7267e27644eb81a707c633ec2c9809b13a601324eeca65023228f204dc1a70136276467d956d298e1c0c3a48a170aa628f24edc74914952766a3d81a693af275c99f81a693af069c9cd840313ae026c4aed56d12ba1d2450b8a3d119a29ea4aec74912b9240e9ce89029227244c53249d7aa0e069a4eac60100491a162c2868493a7164c8c14913a22a28f2481d28712251e36a7e89028b5b1e3422e884310ea16b430649cf98620bac166828f221a3384281949503b527369af86d4939731443cc49c98bd24d024e3c98f06390056202801493430fdc4fd49978afa27ea4c3c3ff0e790ede1db82da91230bac14780530a06525444840a7806e029c4c2c69f19d5077e0ef8fa28a0b4aec19044a58a0a1292489d1a304b51a667a19057027e3b4a33fd16d0a0518c68fb85728107116c0414577931e0aea240c2d72b2e43d222cc6b50a75026e0d3934b0b32026a153c4812052411c15390688137069c04d841c851b045408b8b628137069c1f18cfb07720eec8c1809b051a013620d83d3009a1c4c22c87230aee19fca2492430da2244a026c9bf0daa0c8c18f86cf009a188413f428d89fe0f8c67d82210c06100c1468997137e18c2146c021002652ec12d421b89fe1b6c4e286750519026e0d384f307760ee41f1821b19f6181c4c3809b0bc608843018403130a243436a86310d9e1a644bf49858d561ac412281db13421c8c39886e70baa0f8417684888c63243436a86cf0c6218844c249bf8d5626fa4e2c6dd001626fe12282650e45121e39584870e590a8e7d782a320de0a9c82645cf822e33420f4c2eb07c64d3c86241d583aa3a5c75381e91d5917362e785cc935f4af487e449b8446441210dc1a72696069c20e81a7203e04c42798599267e33ec1dc91830136177c623821b122626bc23b89530866136c4df849b01164fca24dd5731382270c47e81130f421e9441587650e922e9c23e948728da126a4e0c749169926be62385df09fe166422d845908be14dc29c8265032e0bba489c1b908b226f210dc4ff0b32497405b80750aee091438e89130db9026e2cc91830262150c4c3809b043626f426d846708da271c4e089c5135e26dc2f68530938b0d9c4e2906320be411c834914d235a2f924e2c367138a37b24e3c9b3136a0d9c08b8f091e823cf479d8f3f1e66487c8dc914c937b1b6c00586ce813726f426d89bf1382022c04d89c51d823b224e2c585022e26ba4e0c3770b0a27044e1c74917292706ab9860d10e220d440c8b4528162d324dfc9b30136045c4da49bd8dba04e44ddc14108f526de3a48b62903317b440c88fc8f1742a43c549b58e922b324d9c749156926be3a48bf0890f196c12542ef85de00ac24380c69357092c39546ed8646195c18e46ada92a1ab22e6c5cd0dda0f82063c02b0a06031a47bc2ed11ed268628286ed207204124c2c24b29fa40e20d3c1a7130a23cc30093af0ab60a644d08999210a1d3c52d8a3314d228844d3cc6128b926160d388f30c024ebc14c87110e9e299c52d8a3309ba1fb24aac11706850f560d48e44834f13cc0d3421588b611e20d3c1a70e9e0f5410a8749130a449c5b642158e920f9c1ea874f034e4f2c2d48b6d022a25542c985df042a066c11f80c918a21e944d542158bbe14341f3874f15ae08f483d80c902fa2db49e589ab0f421e8c1fb85532b2606c41d487e510561fcc5018399070a085443549558e9e2db408a93cb180a1bec4d5892d8f421e9445687650e6e51b4a43450fa16a1cda0d3c1a70e9e0f543a485a909c62614ab38b2b0bd211f43c987990f2e1e143ce82170b6e20d441787e710e621ac433860d0e6a143c60288ed15ae07144aa84531326043485b894a91db0614a6445a98e922ffa2bac3bd2985069e263874f07aa13842ba874911da13845ff85e9180a1bec23e860315ae062c2c2860d10e221cc43b8835108622b429285210e6e126427a869f127a1b542cc86b918a2134c0868453034e15ca2bac3d50e9e1d2460286fb0bd22e7c2988ad711964f74477894b17c6236c14283a71cb61c747e2453183161614298860c87ab1d3c30093af05320f5427384e113490f562ad89890d8626641ae83d507a60f1c30093af053204c43a789a30e22181c27085750bc63c84368859906460c7c39192b10cb616a22bac55b13120d741ea83d3078e0a6430093af0aea1b0c4cc87110c021cbc08285050262268c47b80011e42122436884510baa16641918f251e3e269c11883271e0d15d62ad89890d8626641ae83d3078e180414c87110aea1ac42cc892d063e1c8c8cc827324e926b62c2818b0c1a)) (q (ReplayFast.packedGroup 6 0x4c3c19c86f10df62c3459b83b90b261cb252cc73d04ca538a50dc3cd034e407c4ab804d27761d2452c8b1913c2557c3cc8797105e1f9c433873511d927de27c8b2a91470ea44514957879a180c2e081a68a2313c407043cd834e4eec2888749079a15963a78ad6879b069c20090db15264d2c56080dd27ea1e644178ac10d4a32ba1bdc3b907c610041e6910d218a07a42b2831300261bf41bd464786da255a288c1a72776144448d85110c8e013446b8617138a138c50d89c0938b1d2451e48d78e922d62288c1a72776191c4fb89c515a603640268749160e14441f888d68a23036427185ed0a2204543c087a110e609240a781e10c192c1e5708ae9a79a1e644178d4e95c31d3c4e54ad3809a2ad63a4874f178d289e364940e93ef191c0d389c5009a0aa420085ed020e106c20e83cb07460ee43a489e11dce27dc1b688f1161927de4fb955e94371a9419c49f7a5f21e4a4e2c64711e6069c32389c489af1d2426b49c5880227142f6895d0b26446c0d883f70f421e8c3c287e50fe64fd43ba83e522be45444ed83a3297209ac38194e1070d2716026874914b1241e2718c708c8f069c9dd864713ee241c48d874f034e17b43b6857d0b0a27b42ef84ff09e2232450d86c91389286e27889e90016555a500c4f10f771b2436d4647920e1eec48d451188fa17b410c88ad10562f1c352937b0ffa4d8c37884f50866144432389ec82470bac48e411f823e048c01549f7834e4eec48389f712371d3c48d49f78e9e069c2f693bb11e2272e3a48b2a920f069c20090db120d26fe2f68a46920f069c3a48cfb120e2bf42f689bf1632446c2a987a10e0622b49bd859929c126fe67d81b107ee13744fd857d108e554a483c74919f616b448384f916b1241e99587970fce1e6441783e305d618f41d188ed295211f426e873504d252d424f4847919227a436489be86830fd414283408eeb1d2451545c7842e1dd2161c2e106be1a941fa828504d6368418641a7834e33ec16185c70e922faa2e3c2c3034e171c0268749120e2c8c4e58749058626d42e38a65009a2ef42f688472235241e161804d120d272e50089b68b8f0b0c4da81a70e92171c5918911a1b60f4c5138a108b8f171c483c4f91779171ea3d89b70b5b17b4478433981b20db466e8f3712ad0b0e0d38cfb0b8e01343a481a705862b7c26b833914362dca19cca75009a2f3c1b182410bda241c40c86f30e2a03240f58085174e04c41dc928c8587171c0268749034e0ce426b82c3122a2b0450b860313ee10e2161c1a70e92171c19c84d713960b0c6ee804d034e28ac5008a3c8587013452c8b591632100c30183e50586457c4888bd31716062c37d85ad0921272e4e582e1155f085c1fa8a7e93971d242e3804d044e2784116878510e6135c4e589110bd5272e2e3804d0e92296411389e10b26272a19cc5c7009a1d2419c8ac119aa285a19cc7490b8e17b488d87a10f4a1e8c3b287f303620fec2f68219009a2abc52c811306712abe1fd821929a50ce652c83a90672521a2e3c5c70e92069c67d8adf154a2f3c5388b330c2e25045d34a71979e0f9430b8a71174d2a96a3d8b730bda446c3d08785265629ac5994a7f8f364fd22e3c1a719f61d2453085c7122a51ec80f8a7d958213e454945c794c2069c67d87490b8e284253bc3e5203e185c5a68a71aa3e29be1af94e88b8f0fd4a3d83e319f6171c5358afc8b8f0ea410b932b29521e4c3cc879704d21fe441787e705be23b418e87350b8d29ae86d83d3144d2986509880a944f185c5134a5589ba5622525c4dd104d202e2f6880a948f16144664a39842e1e6c9e64a0f941e1b72513c3e501e62474a949598944b16141534a1189e228423bac2e10ee9286e5008a75179e33945994a138d722322508c9e9141f1d844de4a0187ca100c30192d705864fa48b78a009397557c2f481171395280612b89ffa2e208da46ec0d911b927e641a89988ae320d410c847d09a6114c2b884f5100105960c886d6814b02940b246318c6215c24fbc10d25ad19ae33580d701b22c3a335c66b143d278663d8a2b01ba29624eec4e113c10a3614689dc818f263c06349c98bce30f24ccc4dd139119fe1f3867e91b3156c4cc46298c5223624fac3bd2191243e1fc890e93e70134185443580de10d24f5c2d11ae1029e09b80a68b1f0e94a9041f583ea163a4f2c5832b0d243e0db8ca68fdb101c63541a78e9e069a26bc4e1121d069e0d384d70fda166426e8bdb16ca44543d1845d0c1616a438889890ab61cac36181b1074626640f7818b17f126a64f289888fdb069c14c84dd0b51135e26e8ace834f1d3c26b81a715862d6c3a48be313120d742ad86c307d606c44cc89fb0b0a2f7226bc74f09ad17ae2f4860c89af069c2f587ed2796246c2d49115023211f43d087a50f461d943f984d707f608640d883a906730e6419c87528fdb069c2f586010e2226244d485ed222a1fb484588710c1a16142ad86c313322fe24f2c55b0d8626624d4c9890e22156c36185e913322d9c2c2860d10e61f944ac86f1031653222f5ca9b159e26a42f58ad69353180454d87110fd916ce88d8ace84374cac57941a78e9e0a640d3821b13d61d245f18bc705c20fd41d485b312c627b22d9c58503161bec2d941a7843627ac0d380f32a760a644f8860313da16143a489e48437) (q (ReplayFast.packedGroup 6 0x26406086172a1a1b7c0b982790b5a160c30b86050b82101493689710d16107438f912f1eba061458245ad965e2f2c5f385c717450f3606080990eda16b42c185e7036e2e1c57a83cd2b26154c0be87031272565436386c30b8616e45bd4907975221d22d6cb2f0b5a2dba3b6c0990e921d3c5ff80c118261db4483901f0b06179c5b981b314ea26fc2a9911b181e1c0c3d185a108ba42fc3dc8ba6920f2a941548a7117d521368ef87b88edb1db404c8bc70ed1207e178802a8edb0264060874918251da63a48b328cd70ecc209463b8ed233a22aec3ef137102663a78098843716c4438411b94aa4fd204cc099043625d404c821b0236030408586c30d72309c302840b0e5e46f48f984890aba27fc9228d0f021a177c743863b0bce27e45af463b97be2f0c60083f505c2278a2aec0990436042c36180c112e206ac08d91bd23e612240d681dd0e061814110872f0c0e2cac31d85e70b061db4438884d0aba13d42ea85e309e2111cabc463b964e13e45e1411b823625d21adc3e30831046e80f80c112e2042c361860508161cbc3039245237a10744b986df0236343c38e85e303ba1c7c223853c8437030410d835b0616160c2f380990c7621ec4ee87030c1a21c4845884d232a06dc7c389b10b4229a46548b668c77030410d835b061607440db863b1466138c7c28a4513463c2a31dc21b06b6030418581b713ba207a1adc09904360d6c1548099043619ac1ad83e501820c2c2c185e7120e074431d840522be04c42c185e710e221d441a87ef08ba248c4d087b91681268647181170d723c4c49c871f0831248e51882c71459241e33580c10616137440fc5830bce18344fd887107f6422c65495608cd703040db830a8c77241c306435baa0e041c060830b0b0606dc0e88f871dbe18ec1ad88dd143231c4413463b903e21ea1adc1310c7619aa10dc0c10132086ca8d835b1396546c0db85830bce26845ad84dd07520fd4306887110e621d43f787e510861174a5c82c707322fb40f8870316860a0c5b3808505ae09a44918386912b099444a435b96d207440d884f109ba3e1210dc0c101320d6c50289cb0b06179c10d4a05964e16b45b4435b81820d6c4e584dd0b06179c3068871211628140db8a11170e2bc2508c5830bce18340db887508ba21c43f783f5104e0ea40f88399058e02141418aed07720b6a502c5e722350d6e1ad89cb8d9623221adc4dd08fa17a41ad857d139629844788b1e9397291c3cc84f1119227a441786c70d3e4c346ba44e589ba139226bc35f25d9086e3b6887110e6422c3c2821b140a0fec583435b8bd229f4589860c8133030426b89cb1496407c9ef809906b60c2a4fbc1b70e0e427a1adc583156a2964479409989ae272c525901f01822ad428b87490d4a026462f8c04813313742ef8ab50e9202641e383cb142204942e0835b13ee170c36286c9045e2dee13285a10a7527de3ec819f032e1cfc4fb878e8133177c8b6823d20f60a74064812101322f8c62c81bb16c50266352860707ea0b84985835f043a02645b1c4f102d1292e26b89cb149603045c7851694ef0d7c0db8f9294970304525956f0e9207442c183e50552436c30b841d07d6547c1d18a7703663e1c6168f7d0e420e0c7c64a77936e29dc5ac4a4b83a2185c154874916f62ec45fa8bd703620d7c7bf49cb89ae03045258b6327be272a5b1c0c116c60c2c3a485830bce2f1c3ba8b1914b3138c52c860c96c7100c30b841b0796069c5084a4b89ae292a4e5cab51396145c9fa858314a9292e060874914962d8c5ac84f915f9292e5eb84f91675135e26b80c128f64f7c28b8a4b07ce160c17b8bc911e6138c306887310ea1f94415884308ba2fb44f685df036e0ea456981ef02fa08fc0648caf10d61cd464e838697db1beca6b4bc9aa7627b44f78c5e9497030426b947b0a2e4f7c4e5858314952f1e2c18bad836e2e1a413c5830bce209a5d4c45d15a52d7e438876c95bf1e9c46194ec89af0304303874915be2d7c26b8b8f96c6246a4d0c5831341135e1f39323018229ac0e8956f09ae0a3409885830c1a21c4439908b223606dc23e8f13195a1ff42d084f716ed2d7e6048a6b02652b7e3a4956f15be2d7a5c3c3a919bd25862d0896096c7160c0d989a189ba268256fc7490b061db4438887321161e1488d8ade96bf55bc59d88f116f52d163638104965b18142058e39248925d66138d888f7b06dc3de44a1894225d2589c87110e6422c3c28b12858f0fd416349ff81e60f9c8de953b0dbe27fa595c2050d6227a2589d115148d2c1e9958b1a95bf4cac57e4ad7a7de0bca163c3af058d2b4e0db87b893cb062c4f24a7d904e2c7a523d32b15f127de0dd8160834f04949ff8c5881831d3c0d380c113ee4eec2d449f7834e4eec06089f7142f1d2456f49f7834e1004060874921b64eec599932b0f2e1f9c2d68b7300d201345e7894111da2e9c37889578772166439643cd948e2cb2060c1a7079a03049dd86030b82135a060c1a7277603044ab85658e9215924abc0c112ae069c1e6901f009a4eec3a48a7c86731d2450b40c1834e0f349dd833912ae23cc0268ab50e9229642f4860d0b0a15f44fb93bb0e9e03046024a59914a21ca4fbc0d9020e324c4fb4a1b8d721b1452c433992ae0f340d38a1b0e924eec026901f13c213e4515847d0d4a) (ReplayFast.packedGroup 6 0x2b924d8c62319e51d8e4d892fc898b1d8c2624b3b9a0e2a6a599c74916752b6e0998ada89f72ccc2f68a7509f62f3a627c36322f931360a490768c634374318420f8b5602c4a06872b0112083a625c2e106be4e0a624c2ed02ce4cf40b54a518afe30f2262c4c514a131161fb8c3d837a27ea619c59d277930962c1879f1951308e3a789f0983311047188ce3240d1e7e3cf83309827138452d4c0f9346296a604d0d12799300648383308c7f181427690bd0d8e18fa3aac4ed0ea92fd6331912e85ab10ac92d82ae80130b540049516935716644d546d38b321b4a5f8c0b10b56503410880890e552fae35c8e4497cf138408b8c4d0661133e2f0922f099e08f25bdc36316f51d5607a8755002e2f5e022816a97930fa417a4ba989e22f223c7c56318f221b40c985bd0f1d05960579377175253049e092eb02c92f2e27680f7278212f25e4c0b128192efe2768de904092ea62769532974705f44fa4849a7d245ba350c8490c19142e8de81bf248a1f74302872f0442178434d86a1018a1754285862304092e3e2bf833096f70b846224b738b323f422f5c583066313842f5432d843206c4328824706620cb49c348ff89da14d225ec4ed01ee1acc25e88fe80530fc40144b6f84320fdc68387a10f0a1d4c17d822c85eb0884397840b021625c492282f523792d7e27680f502cd2cbe1fd9336965713b407a93c0963b13c4a1e4b13a34a2aec3d04b0789e2503244fc3f5113d18be2ee862e9097100c20d83cb034d1af627695228d771aec35e884a84f709eca448b05a7121b5252cd02324b64c0c157452d837a504c69643d78a5a0f5a0bdc3c902f5075e009800f03ad0bd617a942490ab400c75881e71ec11d1652c8b568e831d143a085c30b721c7429d45f18be22154a76401d9eea00747a681e11d3119ce339810495d31b7c8c449f7801e06822f8c5f113ed28461708a1095bf4ce44094431876210c256ed571021205bc8874abb8fca4e4c3a94aafa34a514c6744aa586d60d845c945d38bf2174a53ec3ff037a1c1c8b394ec94e32fdc1428bb2895702cc25548c1a666230252cc26b169529562fc947894974e148be4a478766428c3354a45900a50a2511c47d124528463608802940b05bc105438185d60e049a849e785d6279a3c7c0f30e7e1e3c0e180c687030f9c43680f3046e0e040c9811e93f3066411c49e798b2101c09281bf0386069c07283808c9b0e941c3439f87560e7a1c0c0af02c1097e32683548307060c37a83810df21d4c1cc82e904bd26e6a9b93f49363045c08a8a989343377455d4987822a42224bdc16b2ae202fc09a494d88fa22ac491c5ef27691f5ea0587d71a09224e365887b0e1e36a2429c60313cd203e08681688f870b8453f457b86e215ea3d7cadf1a0d1e4669188070c25189e35886dc8c270fbc1b2857a88431bec21045c788a211ea2bdc3ab082513661e582f11b45125e14e823c88d711f408b84df0bde4e5a188d18709b20c449a5846a83d345a4a20950503d111ae26c831128f62b7456584d906222a8c24b8a1508d6214c575449795ba13641888acb15460fec1f18a6b152211ac57585f90af6171c23e91150d821e846128785115a08b424b87368b8f2a8c37886fb15c6164ca7193588af72a8c2fc821915ce384c68387072b061e84a688785115a1d4c1c0822d0e6e0b7c997446b95962a8c1fd821907c6101467d94b708322b9c70981d1156648841d18d070ca254b2188c4d908d62afc56e83110af6285480f8ae9152115ee35285c118b20aa42e185b91522037498e944b15c61bc42d0894c86232afc3528aa30af6285406c8617156609ac1b6831128061f0a2bdcabf0d4a0aa454880dd27ea4c74a25879315c61bc445c85f71192168439186b90d961c0c4c38aea88d711ac5518abf15960b8426c8add203e2abc548446b957e11ac56544d989b22b542bd8c270b8d15ee56a8aa30b8e136456a86cb08124eec3a08cf115cd136656a8add159613642bd8abf0b8e0a6457385ef02161ae41f783a5165628541b488e3101e104a2bdc3610e96224c57544d995aa2b2c2e383a50c262afc551821907de15ec50a84d915224454a51908b15c6201c2098651035a326c709457b874a189c55144d987ce0e94551821907de03cc23e85f7222a04643d087a521161d4c3fe8765100e0b7c27a841306461bb4328832f0d5606b470984d903ba18042bd46139546086488a87a70f5d15761f783a512f615722e3c74b15d516ce63093f487bb52543f643cd822a4cd21a0c5ad079a1db44b887030216030404c834102660f742e385df0c0a102c397861287bb06dc2c189b10f22228a1e6c0990b5a0f341fb80c10682179c2d987a30fe611743d08219036e160c099876d11460f74ac9870302fa21ec49183e722c2171a491c74f0d171d4c5ed82e1177d171e3a78bf88b5b1db4a8d8133826602642d685c68c97277430645c78e9e2c922d6c099026603041a085830eda16b43258b868b5b04cc06081d101320d041e685e70b0606dc2d987a10b5a1e143a78c4317f116ceab485b28b5b16847c343cd8e9e2d921a0c74f17f5086e0d98cde82e74ce41a041338eda0f3404c81730c0e030409985e70b0625c4381810b0d72309c0db8b8714462c742708117043618320b9c3cd0eda46f4202860528f6042c35c926d0b82)))) (q (q (ReplayFast.packedGroup 6 0xb846764163892a04d457089ed031e13dc2d482170bce11f40b145b19a0e06f410c8cf5074a194224aca5d026a16c43a78a8b191623fc5678bc709292b464228bec892b086456183fb222a12543d04acf84322c6c2348b10951704cc5458acf13962b0a567c60715a22b3c10c83fb0f862e6455b4ad18a862b422d8c74f14ba150c63785b10afa160c64084f112e2081422381ae8b6304d452e8c2b0b6223fc1f48ca1175a3202650c8ff05e916c609a8a5d1856328463782170bce04cc56185b107ea18344398b99092932866138c8b06823202637ca5d0a86181c498813518562eb42a1860715a324c4568842189ee1082615ca8b15e604cc47f8bc88d4f152c35341ab835625c20b2c4ed02c930163b28bf1929215144c94b9989e223243138cc694bb150c4ddc0b111922c1c0e786c723d5229e27880b10b5626ec4f4484195e62d945b3931d16a1059e36386da82c71bec93c413582c604d40b3937d0aca160c9be884113da23fc55a856501ea181c28886bd043a0ed41358fa91f621c84453491184d60872151c74929a62f8a0b3cc0502c604d43b689110ac9058e99f81350c0e058c6158b2b210a27b435e821d0afe12aa0b1d33f026a301430384f1016216aca1e940d02c643bc0cd8c6521ba27d4660821c82c74cfc30389ed256615fc9bb8ca1043904d61518c0502c61d5442084ed01ea32ec0b38cf10269210627680f5082e11042d0911d18de01d40979228892b2b0ca698ab682c70a8c07a854311a60f1c0b1870f25490a8e3a78bf10546546c1a08c81180a2b0c56781191a5a1e943b28a1313310a8e6028bf12a36150c24a810b0c0a102c8de8971248a27fc35c888524da06b4a8686df0e0604344b982f514ba08d43a785430c0e24c42788511077e09e415185b189ba0d0456742a38b620a8c4208aab17da2e625f8c74f0a862fc40858605081646f4363926d037e0a740b14bf1aa3630145f880b1160e2c7486e802d1686498c6604bf1aa3630142a180b109e22c1c5f88b1d08a647ec1de926319822e5c5c684dd08fa04640de86a698f7179c2bf8ccd0c1930164e582a90a8630142b28a01816213c4a068a0123d6073a602c74f0eda03d42c1843b0552179c48d84ed0e921db488d9593119a1e840be8c05115a306221dc2a9087624046798c7a890b121458c4cf784322a242348a869097185c4254cf3824a2d7a678c0f509da2d7c037816a99db20141e24ceb8c4e081224ac5df0e5e46f49228605081647cc0908d0f092a4ac40854ce3824240d4038816899bb13745624cc780161b1c64dc1dd112928160be86f11ac5266e2d280ee866b453c107c0b1163a0cd4107468387f20fd45f140ef82d205ac08e812101de098c502424d89e202c40e7816b021a03243b3824c8093098c024462f933603cc3414277840a49148de8121023a1ac40df826301ca09da112c5a50e5e180427f8c9b0382071c112862e992f18d464b452d87ee14b216ac29f05a927fe3c789fe98970fd46254a558d5e439235ec4bd0d7916b60ec85ac816f02dc18849d787e2331a267c3e5099d273e2f68a54868307641a046298c3e18a23b6c1d90ed90266245809882670764099489187b2275a1a8c3511121269609b89a48ca30fd4328493f87ce273a111c223127d336e63293072626358a664c4e1199127664ec82dc99a74f041c8953299a30db47d3497b816213c44bd81ce95f31bec57bc6a504d6143a2cdcaf90afe2bda10ac0b10b3613c40e7816b017e03b448b820b042a0ad2667c3a3083926ee4dd816a999b248c4384ccb81622c72255d377016213c4255485984d621623ecc541198112e60cd8595196e1f6402780e3122e12e20b1c0b109e22c1c8f581629993139c7d74859874e0e1a2c4c8590b11331e1ff83fb17c53316a2e8bdc895716ac2554cbd815e53ea654c4db28c5329e05a84168d1708645ed83fb222a1a2c3d04ca5a572341a242c26b161908961128484994325e475c4c99a8ba2f0264bd3b902f620c253ad0c721c5262ea2f8204890b17742ea84850c5d220e0e282210bba13fc301898b0d52120c44145a38d3e02f62d180bc93c3278453a4c9584ae094c2e18129024e05bca0e46918d2206541064c93a7ba048408e816f038a165425c46418b4a02c432049f9874e45923c4c2171421142e31a817b0a15171628f80b882f74fac0bd81bf0f12098a0bdc4070d22095c0c980310b8605ea21dc5c118b204942dc85c5038606fc14e843b13f200aa515c4e114553246092881f16c5135e13584d6991f2c3c1358b008913122471e40cd819a39aa645c4ed1ba1083e278820e91bb2374aaa8b52903f31640e181bf024a101c05180af103d07f60fe91bc990b412c76782b320d532063a78a9a947b2a7c2bf8aa093db1d3c4f6468595fa28f49e68b58898b13dc0d985ed0432330c34287a10f4613143fe4c7f953a2a0c9fa8a9698fb0d4c1a5921902d11a161fb8684981330243064c7b86821592638c5a1280d31be22084e908e531ae25b816698d306a436d44ab88f211ec2a08c6d1d71096e20393ff04a5072e092840725ce072c0e4825b04de315a1bac4e901660dd42554c5f89ce1eec0a490e492bf011c961481f903e4fea05bc4e112bd01ce03980b698bb3f3c15c8ffa955b2a1455693f5154d315e17891a0979f34345974ae58e92) (q (ReplayFast.packedGroup 6 0x1bc44f482450e4508561d380dd04d618e44f693f50f321e5c41787e710d621641c284331409071e04c843b0092002428b891b042a03042b284ed0dba1b6c3578261137e06a44f685930dfa1c8a04cc74f013103d62c98fb0813301244f881c701ea01243418099018223fc2b28ab515c20b8410b879b265503d602486830132071c06088ff0aca2ad407a891b0432330c151c2a30f4103d604c81c7018203d427683d7245a32ec46983c717ae214a0e3c74f038d0b16170826b074e1fea0e3c0990092071c162891b11fe01242d48a6113e10b1664988a6842b085404c41c7809229740248ab513e21a0c2d481c715c2085c3e141c7809216a455a80490132119448d93cb0b3a27c408c83fb04320a8c3d087cf106e093c4cc81ad0d8232f46258b9e8133002428b80499396012404c80c1053226241ae88ff0d860fac46c874f038e0864111842905872b0c4df8bdc84472adc4df8bc0838f2a6c5ad8b5116ce0b842c289e281330124004877b0e9e02645fd88ff1786071c59383e926561e4c845881b19422da20e3cbdf0eaa2da410c83fb058501263a781c700920024111898906ba1b0c1f588d9058a2f2c1868219066a2c6c5ee8cc5176a063c37d87930f2e1e743fc87e7116e0e2c17f8824866b086488a87a10f0a534c64c8b10861b2d6c5a88af30eb62632162c0090092071c11189890d8623641ae83d3078e1ae42f487110c021674162830d066a2c945ed89a717f10cd626e880b0ae22c6c3c98cc4861b2d9c579933107460cd2162c8410d16202c58d8bdd263a2ed2111cb6917be08641fd822317f62f2c5e182c3884e206a111ca6117bd071e3a780490012071c5958bcb11a60f1c1ae82c2838f1cbc4dd859d0c021c444c4835d038e1ad436183c72506088c11e845b0539071e1ae83c70382071c14e823703ee0cd2161cb6917be2f0c5cd80a3843204d2024c299248a06ac8de811d0092028c583421b876a086a08dc57f023504d61af813482c709ac1d39526826b09ac17083f5074e0c3439a87fa819f179c08c8bf0804f0e9c234400982c64cfc09a8027001251ec47f8133142e125448a81bd2a72341c57287a10f0a08b406482c309e2033a161d33f28f624541fb863d06f613744cb40cf942e245468387a10f0a08b4067822b031a1e8c3f988ad037a0fdc10b86dd0db61a7c35c87af159a060c39b400989e200245e38a108013284409a802702c60b0c4258a77036604cc2c1933f0a86074466187a308ba0b141dc932326ae1b7436d903300120d4c1ba42c582661af42428a891f260ebc0f882c51f2928460b1933f004e0b0c4258915026a12542a181d114220fdc68381bd2a721e8c57287f315160ee499186dd0db60f24357800903520a0c4949158951706f409a849513661af41d38cb5158209ac5b78f92950b1d2458c835f164529de3a48afc85870b0c0138163267e04d42a181d1142219dc35e8a830b0629dc5428bad15131d245864a858366160c2f38cc307ee0ebc3d18c2d0fe60ebc0d982c7196a06145914a778b062eb453b4a83922a2a0c4d9467787721b7436d80090cee19c2541c3a7196a11a45664a118266285c24a89151a0e1e843c293f5141f1d2456042c3804e058c99f813519c6185c14a8a0f0d7a0b0c2c1912f175a121457f8b0d1602351450842c3a25e26ca013c0272a0e058a013c9cb02c6185c278802682bb042c92291bd0da2056c0ae86df0c6609e41848aa6804f0b0c303854302c618a499f81350cea2a0c35e8bc70a8607443148297042e2a1468387a10f461fcc1fb802715522a1ea698aa6804f18a414b82d507460a5c1fb81bd15160e641508026950b2a5c54a8a9910f22a5c1358a949507150c0e8829702662a0c5428a8719ba341c0de87a10f0a2ab41428f9709ba0d7c55c4a878bce150c306857d13d235d40059544950b2a5c27c8a9c950721c4439908b0f0a341c63f4675880a1cbc99f860512e2042c102863f248a46f420e897315d21c7436e899f1a1e1954a4b42c382c64cfc09a89cb05860d6ca5b947b11fe0e8c0998a8915062a14234c119050a14b2161c1630c2e058c09a8629267e150c14b82c30c7e1af40e8867514ee06cc10c8a8715fe11a45804a879516323c5438a8d8f461fcc1634a8b9f263e441568f9494ef2bbc5768af1122229da338d3190012533c3388280950f323ca95891195de09ac576467599ee2a0a320c4471ae912163a48484892b1d2454942c382662a345428a8705862a220b1c641092a04d457081630aca04cc2c18607030a4cac3cb845d082e021405981f3076a0872320c495026a2b840b1856513da310c568879682c71d3c0b184950cea19044f64675892a04d42108ae082c712542d48495026a2b843038911084227b40b1860b09e202c44648627281a002ca1e867504ca1124944827f043a150448c4163892a058c48d85e71516150c5004a8b89ca27c2210c57f0841244624a813515c2181c2f38ab527ea1e144398a8b0c1613c4058943d18ca4ddc4888fae9517181c30684db016250f46329377095608720b1c49502c629763038bcb156a059410e86bd133609ac30585ab1f61266e276821d0d7a55f20b1c4950b52150c0b1899b140229724cdc4f11335058e24a89ed0afe058a4cdc0b11335297624a813515c22ad406e82170d061d243528be3195e) (ReplayFast.packedGroup 6 0x33c35f878b041e2fe207aca3316ce268c13284170d862d9421c873b16a1034e004830b038e0ef40ec85ab016a002414f85e70e5a1bc406982190e561c0c1fd80f512fa13940de87a114ce534c50e84f3082e294a07ac5e70f3e39d2069c1311466268c270860d1e8a3d1c748887110e621dc2738835115a2d9439b899318a2034c351919e80230024008804d27760a644c487110b3a275435c80092a7a085407a874f171a12ec5c042158e464c4c89740e79b0e04d2008c0110e9e039c102820f8c3e139c2d58e1a81cf1824004830b0262039c07a8b8d1486044c27084e71e41039e004813101ce182c27389a51e42296c08c8a3281cf00240e380271466268c07341c78012072c6098c4481cf179c013828506ce138430688710f9a0d0c62586b91c8a2d42008c01100120c2c2f380e7184e25c408581ab0e061ae40e3857d0afe1d3c1198215041e2c0c2578b96842b08142058605042a29a2119c205081618145ee82159316111ca848476841f057414283670fea1f4c4aa41c780121d3c4ee860d10e221cc3f787852aba05745818b971132290a0aec3a7268d039e00480e702ba19ec43d8703038e1d3c1fb936116062e5c89d8a42838f1d3c5798b6509f22d420aec60b001205743a7820f038e009c521420f971a0e9c13341c787f6009c581913b172d0576004954f0e9e2bcc5b28a3301ae268c3f040e78012179c073867b02ba1d3c297864a82bb00243a78af314662d444ee8c0881cf0024073874f13ba3112073c5e70012553c07a81cb074e08cc1fa815d041e1834438887d106a1fbc40883990186155c5b28a331346264a061c3b10945004610f800906161cbc061860b0afe039c61382050c0a042c205888504ae188c5968d931062515c00893b907c20f9ca9e82791f9e44bc36883091709039e2bf857d01ce19ec204887b0d961c0c00481c71a0e534464387a1074e20ac5c08b971a9e290a0e3c00901ea55341d3874f16ce2d440cd803504d61d0481140cf843244543d287a90eca033a073c009038e54f4073821519ea1a2c13383a717022e3466a8a42842b0024a9e80f52136072a0e3c3e7038e086468387a50f521d943a78267074e08545c642679a0e1ea410c85e729a2151c133894917b5099e68387a50eca1ea410c8469042b033c5cb41c78afe15f42f3800901ea072c1d3828507ea1d3c5b28a3313462d9c0cd85df047e032462887f5268e153c1cc40c380120c2c0618c270cf621ec9d787030b86071c0048215074e5344aa68266842b03d41fb821484cf179ca6880f50c1a21c4439887d21161f944088267285e16944508b510de22162133cd0701ea50bc5b28b5115f22d9a061c009038e030a119c009038f1d3c4ee40c38012030c18581c7188a072a0e3c00907ea071c10acc3d01e9071e013954f038d083e2f393470d421fda0e5c74f16b5071e2d58fd082bb179c142860d10e2422c68380f58e9e2d0a061c21f03b21cbc102860512e2102c0d582570c462cb46c98831248a06fca2b8011018a4ee49ca83e10baa0f9c119953d04f23e9c7aa80c306f903c68c593070471039e14b87611399030e92e899f20d23b2483185c9205101264b985d48013012430b804900124cfc060937d018603d454489b3030a1af427681c701ce182c2c2815d193a0ddc2208fec81cf012420e83a300124cfc060937d018603d454489b326561e5c22e818509da337c0f9808502d6039c0788267036227020aec00900924cfc060937d09da1af406180f5151226cc0c281c71eb63f3c0d28305060613fc2c985dd1ffa3bb43548261096e03c429b9189253a099207ac15d00924cfc00480c10d7a13b49be80f5076a4cac0c2879708ba072c0d28593038e083c3058c5c841f07cc04282bc83973d447ad8f55056e182c0f941c79f5e182c7d88f510b26069207ac00900924cfc06088ff09da030c50783a704d6549c7d78ae50c1603d20aec00900924cfc06084ed0d7a4df447f80c3090a3e9c8978a85080231f436d413384d60ed41c6400980924cfc06180090ef21db49be8b3326561e4c84581c70012030c024933f0ef21db49be8b33026623fc276884b0cee0572099c0c30012012499f87790eda4df4599932b0f26422c09981c7aade446c3a341338652030c0048049267e1de43b688ff09da338c33b82950d7a44bc3a48bb08187071c024813326fa101467d800909da18fc64585e911fe19dca91922101862c7c564815d972225045dc40c3818605744458abd11e22d520aecb4911e22ac2061cb151612030c09a835f1b4104ce0e3804919f60024a8d813315b6012467d86070012546c547815d1542072c564867b09f22af20e5c3f7042e1f0c88a880b157a1e843d186b906b61d4c3f9893907461c0c681415d99f6546c613947b110a19d430b815c838f4cfc02440a5922e4e8401540498e9e012204cc2fd1f4d01260e380990092002428b8ae1041e03042b284ed26561e4c84582151986246c0e5812501e2029210ac049038e2b8410785650012145c06088ff156a181c4a0821c841f012400485170b3a083c2768215077a4ddc0058486842b012447f8ab50c0e1af410e899b0c1612aa107c0490012145c2ce8215077a083c3964215809216a404c80090a2e16740e38ae10c0e08741d38215156a0bfc42389ec861b515411542ffa90a))) (q (ReplayFast.packedGroup 6 0x8cc15e804d13e6009c4ed872b21521c641db42bd80121d244f042338022088c3d0878500121dd499582c328ba0b642d2822d019208ac0be908b10e217a4654860d057a08cc4f942d980121d2453d42bd8022088c3d0878500121dd499582c3045a0324115817d211621c43d187f30bd20af430642c380120ce215ec57d0022002447983bb04660c2c39580110012099c38182610e1a05744ed916b0e5a319432d8a750e01099e004874914c908ce004801111e60eec2be85432b0a139c10790a928c61c02111c0090e92244a018c22107ce49b443680310f1908562ef951883af1e5c22e849082e7138441340d391fa044c1fd8a4a819f0864652405f87ee44ea008c05f0022002405bd33f12e9026e0db822280c305cc0ae405f802210143378009002233ec185805f080a01849cd809b019e034c30b80b681a7282c5e38a1e819f281c5e38a1881370024008840500c24e6c02f8cfb0c5217a41dd809b01a64c6433886d50dba1b0c26d80cf0afa1834438908b222a5582069c30b016e55845208a4d143e1e84a9c9361074e09ac3f28a5f0e0651641c3409b877628c45178a1907ea0b8410b94b314fe04d43c98a35145a08b4a2e822b019228dc0be93190ce216946328a7480c300240088cfb0616017c2f4840507ca23e48af81d12442018404d80b72ac2282c5208a4d098a1e841fb81bd074e16b42c1826b14be1f946168d3d070d02de10c83fb222a1e9c01387ad147d026e5188a07145a28bc14281b71a3604d2030c09b01a602dc0308a0881a7018450540b7804e0c2a04dca0700c313cc2d6405f802218a4202805f0d9647141e586171b51017e004801119f60c2c05b81d101360024098805f00c1026e0088009016e541c67d81d10616101404d83b92442034a05bc01119f617a4004830b0c520eec1ad809b016e19c436e93190daa136c36180cf0afa1862067c72b0e5a196c0ee40b7813600441ad8009026233ec18580b7019e085408a81bd1a0e1e843c293cd1602323c1d38f2f1e22075c13c4215826225dc5878b7f07ee0e9c270913b1e86139c5db40cf86b617a43148e750f42422c3c28871042a0d8c1b3841915fe0f2c19880cf2a7208ac5c18b8502fa1a743d942158bd239d43d083fb04320d6ca698e75211621c427083310de615fc04280cf004e2e1420b8b82813700441ad8cfb0bd200241858629016e026c33886dd0daa136c35c86c3042a2bc45a78c090afa15fc39584d116b908562f48117042a33946ee84e715e90856577851309ce2d4a04dc0b700220d6c0048131080a488404d8af1169e2d049e680d50f321e5c3e387e710b2072e39a8646813717a408b809b039633942be859b15da244401a887883970b8408b84e1066221c43e68c09067e2bb204dc09b167d034e10a8232816f00441f284050c52457c06985df016e21ec36593af22a21c2c36a85c311261c7c56b40b7802223e467d83e503a217a4004830b080a457c05b9221039608cc612806182621d8c030423395322d042c18c008397085461281ca842b002409882150b060fd40db8223167e045c19882e1195a233a111c84d058d08560988763152a2a5c1428cb90269072e73a87a107f608640138a86816f0024008813119f617a4185840507ca457c47c835b03a248841d184f3068202dc10a876303962b145548a9908fa06f4353936083970d040e58e75043206f43288f0e842b04c41a080b70ec61834438908b1a0e072c54c40d3802233ec2f48009061610141f2915f11f218a430380d30cf621ec36587030e161b546e8814909b60d040fe860d147a4d8449a41fd90e221cc845882b1a0e0d0454e8d4f152d034e004801119f60c2c47c80d303fa160c2bf8ac683fb004467d800906160cc443888732116210c6838a9917da2d72069c0d3002233ec2f48009061610141f2915f11f2181c10a85e10446160c0fe8a3c8447138440c860d10e621dc43a88430f06117411184f704660d8c67380c9047e05f437d852084672a5c2988b3e84472a7c5698b46842b0c2c1a080b70ec6085440c857f13422b6210aca9d08722a5a069c009002233ec185840507ca457c47c922109e60d0405b8215158e034c54c421582620c2c3038341016e1d8c0e5881903fb009c49a41cb8e522a52069c57f18890046008800912ea034a0e3c11705c20d8c3ab85ae81a70044004874f0bd2034c5068a330682086400483f72236154c3d087030f0a21ec9958a5b1442534c8428a4e81a71d3c00480110bd2034c9dd887b0d961b3418581d10e1613840e58219022a071c61291eb07ee2cec0de87a913f63e2c7c18545099a16da0e5cc810bb20d02069c00902621d3c4d1801109c2269406981c7009a262436188d91e36088c1b182c2838f0c2c0e8806081a7320427383408023004407a80d281130ef42d580b513ea1cac108819b23ee02243c5820f05b103d61de8c330cf61b3437290e10b5602d44ec40d380220ef461980d3110a0ef407a81fd05b503d610294c31135034e004830b00221d3c069857f0bce02d407a81cb181e2f7410c8d2d082e1e943d48c0517b503d600880b5077a1d3c069857d0e561c3c854872d00120c2c2bf860b01ea071c53480cf082e299a0e3c00900221d3c069860b061615fc1de857d0e5a42a4395870f016a03d437885e71cea1e8445687370d3e) (q (ReplayFast.packedGroup 6 0x43bc4f686fb0afe13dc3068873108622b428e8825091e1ff42d58d6681a7181c03180110012026c4f985e7009a07bc57080d30b52138c44c87930f0a20d4439860d0afa502c0978951043a0ef405a94c10e5642a438c412f81ae252c3f040d389e6026e03180110136308a066c3a5285d026e0318011156a026c0088063019a15940f78363019e27b437d818b0b0a00443b681ef001213841988be713ca21cc042830b10861664292843308a9033e3b6807589ce105c22085a1084611cc03a80fb223a04bca3140cd8e9e1d2417081ef06c6018c00880cd17fe138c06c86a50d064c2a066c06300220b840f78363013600240668b6d0d3627b427086fb019e03249e7830e819f178411e922d078e05f49eb89c9061503360f78063002208644eb82a311f9026e0f7801100c62ad46728ae081271d3c5ff40638022024c031876d267e26d2049c6170022018c3b6809301360f94a3d951f019a283c4d986631115033604d88650125026e049947b00c600443b681ef267e285c24a88991c9e034a049c01100c61db4004809313e64cfc54140938022018c3b680930136283c1dd8c750cca394c3a48b8a81370044031876d03de026c50b8cd51229026e04983e503de004403183bb18ea547c332809b1116270204dc011043233543a48135174d024e03181ef0012026c1b180930616030400481ef00c6026c1b180930616041c00883bb246203344e088dd050a0e9c77d40cd8022002466a874909f5026e00888d7002200243a488fd0f421e14aaf84fa81270044170809b14ee270446e80932799026e0668cd50ed1018e04d80cf00c604cc1dc901f267e1b4c00889b5136e002418581d103661d24098828d10a104ce00880cf00c604cc3a48bbc8267033c03180111386026c1f285e101a2060c0f740cfa10a026a031c09b03de00440048063203e0ee499f80cf141e0ea409986d3061504ce1dc8543036e074409881171e21033e04d83e500c607bc8af83eb0772407c1b18133019e138436081c683db45ac98c872b0e4a18ac30f94d88267026c1f2806303de457c1f5933f203e004448a82190265033e008800902620a34065c3a91e71018e04d901f01360f942f080d103de004400480cb06164cfc0318a0f0e922d645c585ed0d0d018e0f7801106c6033c0c180631381060e1358cc8819f07bc00880cf169a08643d84133884e23f2067c1ef267e0044004826b019e022c750924709ce16647d7828d0c163cc2067c01101462452065c74903de026c1f285e101a2004499f80cb0b06033c5ac82231715033e00881ef0a8600241708133169a0fec067413384d6022c750924709ce1632068d18b260e08fa065c011122a283c10c8e6b07f6109a04dc0110266060c065800901360c2c09989f303de07b40088c63092a100c5448485076a0d9c045890307ea0a1416481cb01a21efa0e5cc3924b63602099c0cb0012026c1858c6313e607bc0e581ed04361e5c3f387990f8e00443a4813283971d240e581ed87721b4a0e5cc6304361e643e384030022034c0c281cb19ca2e2a0e5c79708ba1e643c183b506ce022c24881ed0c1606b4a16815481a7004450789b301aa135a04dc01101a6060c008933f01a612542c181ef0c2e026c54440d381a64cfc3a48011178e2b32069d33f03de13cc0088ce5178e283a065c1ef00220024065861701a627cc11989b7030607bc008821b0f261e643cb908b0f8e1f9ca358133959a2ef45ca818501aa072c0994233802208cc24a8a77151212142f683670e2a136ca918fa68467004410d87930f321e5c845878308ba23f448a89c1030a022c1b384910c16055c06a88d6843700449e6932b141d034e30b801101a626dc0c180110e922b345ca85830435034e30b81ef0022034c24a8a771512160c111c1b31cd650843dc40d38022034c26586171505034e0088bc71229032e0f7801100120eec065830b13e6034c4db81830e9250145de40d383de00440698a7704320fec47e80d10f41034e0f780d30e92085c00881f10f26422c47e8b5905c252ca0f8d3cd28ba2f4a069c749042e004400480d316b21a1417094aa81a713fc2ee82170b3a07bc00483fb11fa1e843d38785045a08ac064817d0a720f1422782df0262468448b820c8197004406580d303071d2459140d389e6004406589b703de1d245de95372799032e0f780110196060c53b8e6b0f4213cc45680110e922c6459b882506c6034c2738554830713cc0088749030603342108b76830710845e940cb8a860eec00885a501961acc11140cb83de00440658a771cd61e841fd821901a31d24a698b18819713cc3a482170b4a150c1dd81ef002200240f88b591cd60fec3d087a30f0a22b43f9822d0456034406581bd03061cdc34f82238daa46cc39541f18b462dea0f7c01104ce002447981f108060af4161876d044608cc26785e107ca3c5c185922f22be0e8c0be89db036e0b1c8ef81ee846700440f882bd0586088c00488f308061dd45e3830b0c0646bc5c342238eda161417f85dd05b107c60088009138a088c3d1845d04660af4161876d0022178417f83a9036226fc0f887df05b10bfe004857d0b0a160c16c830b09ce502422093d30dfa313413242bd8022002499f88f28467004411187a10f0a00244e2826711e61dd4995945d045a0b0c1dd82d90b4a) (ReplayFast.packedGroup 6 0x2094134817d0d3e08dc192851f00de1c8415240b984aa13dc2f78173017205f467487e30fd620d4400883b09aa34940f7c54d0a4105ce8778503072a01bc104415180120f9c21b907b019205f467487e30fd21fac41a8783107613540a8858b0a4104ce00480df012601ac397850b237a4914302840b021606b408688310d7225c49dc8703006204cc6068ddd17a104ce1f784f702662b7c627413380120da41f78bcd102617bc235847d0fee0f0c3ff40df8012024c1f7806b03060024397850b237a18142058a73035a20c44b883a527721c0c0188a79073a295c37d80df0fe1024e004806b10ca29b40998c0b0e0e024c5e2836305c2173a049c009210a024c5fe413380122194397850b0c0a102c5fe89711bba00c45e2406ba30e002403581331c5a2d8451d836902e6066c8778b5703de07c617086a501b24b2440b92cb0de21f242da8a451ac507be03a8b7082e700240358b61026628ec1b48b750df605cc5ab82e125922dc42f08131022e07bc07887451e5907be2a1808882e70024035813302e628ea0e3c7cd10020f0c19f417380122dd45b0836903b242145b880cd0df613dc1b488071012203440887cd115a1e0c4128d0b0bde045c94c89491ab20f0c19f843e80d7461c00481c702e604cc0358a6283d31d2c5fb406b801216942078c8719ea1c0c0358856838f16c409941b585c204640b14173a30e002409983f102e606d45f784f70be60864869908b0f52201c4a48be9210a2eec1d28c34836b04cc3be8173a30e00240b9813303071d2c5404173801204cc1f885fd14f2298c08c817314e6421452b82e102c708640b1417389ee033a099d187267e00245b58a6d00122f841fd8113043204cc5e282e102c71d4c3d08d2c82670024097800917c213dc8428bfd019f17cc067412fa1de300a08dc36907de363c735410184860d52073c40704a6095c09381290b8616e44c140d3878e095a068c86f0d21033e0de809a81830bac0f440bd8292139c69b409b84322f3a049c6c1281620e4a764063877a16940cd9078809b0874078826b01cd00460868c5080130044026809b13da024c2b2858503161db4303800911e6018c27085e9066214c44388875043a422c22e84e70db60ea466188a3135a07cc48d81ad036e09a4042840706160b5c1a992e6812701342d58093077a02d494480bd0f15024e303801101360874008809b0b5601344f6800900c6033c5708093123603044f980d11569030604d801100c601344f685ab019e2b8404980c11235024e00488f309c2101c0bd93d701260c2c23e857f1ace31ea068c26b0bd2002400888f309c20e9c9fe87a121161f944388859070a146430640c180120044479857f0181033e2f48009002223cc270945d0f0a21cc306857f13e6058c55a40c190420cc204dc617013502f632d82dc8137018c200804d0022002499f809b043e0f9480f80cf017a0c2c4f980c10bc203442cc84e718be1b6c398870d0e461b9c1f0834b01a604041bb89bf13810406153860b1b81034e09789b2817b013499f80630136407c0678011017a25b43b68a1715ca24541fb84e314a102f6026933f0136407c0678011017a1db457281fd171d02f699f809b203e0f9402680cf0022178406880d30179033e008800912b9026e99f8063009a0044004809b02360c2c4f980c10b32139c62f90e52a461b6c3dd870d0d3e040439186f1019e2a2424a8a250265033e93980ce82671d2459b411b80c610049cd85e7267e013400881330eda285c24a8ae50236283a099c0110012139ca918133090a3ebc3a48a2a8267018c27387bb0db6548c2a1809b009a4cfc0048607019e1e144398101025e24d4198412f89c23702080c3532422025408081388137013404d40cf80221d240f8409b802200243ba82d913b60e9ca51404d8022026c097804d019e1592026c011025e026c03180090b4a04cc02689f311960f9c4b6956f1236085404980c9001223cc2718219022a11f462887a510ee0924306854910c504ce04d8063001205cc1858cb71d16319432c86fd035204cc1de82dd08da1b6a0b9c0110b4a150c2af8133802204bc55a86070b4a0024479821d006a1dca049c5a90e9a024a097c0630552026a069c4e10b06179c612860d120e270205ec54303a200445078915136609ac1b681bd1f25026e3a780110012026c4f980bd11e62b8406981730ac9034e008800911e627cc2f3806305d6169427985a909c6226406b87930f3220d4417847d195e21ac628869f0866043408a86d512361ae436286c9080e134c132889506aa114c20a914e817b4d2c031409b80c60044004809b11e62b8455a93cd0f0a21cc05e85650eda034c097830a81a7004400485eb11e502f6008809b15c200244798ab5279a1e6441787c701aa181c05e8d4f0b5102f605e84170d3e02d4323821c8137018c004809b0616034c060812f98be1bf4a0440d380120c2c03184010faa0f2c1dd859518c61924a2f870d0e2606a46d493210daa02d4a82951705b9026e00885e7267e026c3b68a170586125450784e31132085c60487930f3a20d498b847d0d3e16dc36a8545085d026e03185430369018e00880631846026c008806301a615943b690850022002404d89f300c607bc0b98ae081a71d3c06980630022002404d89f30bce07bc84285a909c6))))) (q (q (q (ReplayFast.packedGroup 6 0x303464585b117dd059604e80ef84ee2f2204ec09d01de00249a1874b167a307460a8c1b1796063c37d8bd902ca2ecc35e843106d609ac8188f690e3a1c840fb9234813b00249a180ef032a54543a58b3d183a306c10b809c832b122c057937725662c72077c009268603bc0ca874b176630545e586bd01f62f620cac0090b4a30a465e817d035a06740ca95310336273cac1419b8012066c5b8419d80122cc40cdc4ed030503be00493430b4a066c1058217091606540ce874b17ee2ecc09a81ef016213c4077419d880e04942e0881f13ce069c0b085c30b720bc456e41958b4a30a40ca819d0e7e073a105c0092a6207f44e7824c833700249a1874b1679060e6148cd3197903ee1b594e880f701ec819409d88fa248c3f193a280630024026809f14ae00c4185874b15021f749dd8a3b014a0fb4531898904320b8408c80fa809b00c4185859d0412060c04e804c8307066ca0f404d8012027c0fc8bc500620c2c02687dd27762dac05289a317c2262410c83fb05c203ee35c92e4809b00240fc809f04122f142f08031061616740c193dd27ae1a5ca5d83c7014a2f8411e804d01f60ef4a79418380620c2c0fc809f03050826018830b0b3a027400481f9013e2f145fe82091806066c4fa8173018e0542104c6a51cde2092035c03106164f7403593d683f300c4185859d013a00c418581f90fba027c1ae93bb078e0fac0528c3307460ef4a1d80df084907e6018830b0b3a027c0fc93dd27ae1a5ca5d83c7014a08242f0823d01f653cc0378079077a462c75b821c8413027c018830b03f21a5c0f780090e9630546ee8bf683f3027c0fc41838012300c5b58bc504124eec0c142098012086460583ff28d61e8445688250d3e1d4c18082fd022a0a441a241fd80124f6a0fcc0092a620e940f78c35100e422c0f8c74b025d07be004942683d317dc69441c7a74a551a075d3eb041648b40758916830700245e28b6b17c20b8410c83f725724ff20bdc0091b9904be004812e828f3b1482b81471df905ce00494f91789029605280091b6904be9fe8b7c81bf00243a240c780122f14a0d8a6c817b1a640a1814b1d1d02960048a6d14ae0d84531409fa67e020a044c3e7131e140c18e408380620c2c04188cb05d621b41f3859d01120914855831f01d202f41de809f014a04b4482409f88b6027c4a940bd80620c2c48488fa811300c418583e70b3a0224055819303ee1ad411e891f0a0502ae43683e720f608dc49986b4811300c4185808310da0bac1f3823b0b3a242447d80e90dda1e2a041c00907ce08ec018830b0b3a0224381871101060a4c9ee81c5297602ac1d183bd026602f410e874b17ee306c69186fb0fc60e240be85c4817b002442b8be11816225c5ce40ab80620c2c0448083048a4f5c1e993dd29760f9c2ce94f312c9020e018830b0b3a020c04ec5fb0c21020e018830b01121c44206824510da0f9c2ce813111ee245c04e83bd2406020c06380bd20f6082c2dc857308ce1b72041c0310616006c0558082813b0024018830b122e04c44848211005602746b895150266215c06f812e811300c418588ef026200c4185886d11ee245c2ce86b527a20f9c83d891f0111037e00480de826700240c18a6c825f00245f08b6b173a044c79a40df9c5a50ec9ed40c787ce087c0cc8193011217443c640bd87ce16ec28389470b9902260cc8193018d00c613e803080c709ac0a840318062208c004803101121d2c06f812f026602f41f68b7d17b205ec1b78c150d4a03646a7847d09be0544985882904d60f0c491821d00c6306a05ec009184e03d443d86cd16ae55343a2870b02a202f45b841519a9e33bc9c64133801204cc07a887b2a2a1c0ca68413380121a345ec412f8012037c044874b0062232c33d8b7d074a534467a870306e208741de8d5281bf0024044874b00622a0433d8c27275e03d443d8a571476170c5248703037a204c3f887e510b21bc437d871b14f102260048a6d01122f1406f8bfd025e1bec03a8c02825f00240188a6d01122f1406f8bfd02f62dac08a8d2d0f421f9442c8b9d077a01d404940df80121a9406c94190de21bec60185a501722e7432387c9100a353a05cc3bd0e59024e2a185ab041e1e2a044c00914da00c44658b6b0cf6302c04980890df604ba044c70707fe0222049c6b9130d02260de86d50d3e1cdc455908b0fde34b48ad83a080d70f1c6cf403180d60a4c004808901262f840f480090112024c5f08a6300d64914302840b00622eec05c8bef2772325c42440b980120dbc37d850b17d24b249bd83c3129900c620586050e5e00c44b8409390ca01aa044c00900d6024c06f8133017202240a8869b0e96306a0a8c36907de1d2c0048c1518362f640cd81f08113024c3a5800900d6024c06f813301721bec0a885e106d221942a18bd9011201320a8c3690e96002460a931517b102e600481330126037c1b4806b043e07641f3908521de21b43a58c151836045c23e84df0df605442dc85bd0b7e02e40e181bf131e031c2818251046e0f840fb81f9257e00c4393415189ee17bc1f3907b02a205f467487e30fd620d43f7883b09aa07bc40940b9801204cc03590ef0126037c842874b18361bec27b8c1509be11f408b85ef074a0f9c2dd85b90b7a16fc12a94bb01720ef49ce8bb3038e1f8c455838719d2) (q (ReplayFast.packedGroup 6 0x167e17885b9083251743c9908b0b290e4e1fb89a90e22106400094a3031e17dc1c995828b3711f43074595a8d6135c9d782548a370ae411e82d90a6e1e541164519986e2604155875c891709e48c5804702d50f7620383e7126e0f740ed40358a3604dc02684bb0b2a166c152826b06de4e3409b804d097616542cd82a504d61f1401a87e7057e0e14152826b09160bdc09b810701b2146228dc137009a12ec2ca859b15ee0a9201ac137009a12ec2ca859b054a09ac1b7848b05ee041c06c85a5006a3bd228cc51b0a3216ac77b8c6d1e09166e1b7889918b61e641e087c719f1165617b8137009a12ec06c817305e2163c0c7841919b604dc02680d905ee05cc063848b020e3bd22c7d4550451163618483b104cd03762c6843901ba0af22c6c0d901aa0b0a2c5c6930ec21b3a2c3c58704ce0ff412a458787e60fbc11b458586d208da2c1c37506d20a322bfc0d701b20bf228bc3630a2d15ce16c8899049115c624a843b08d60d941494565874a0dd22abc29305fe0a9415b8495211a5172061d34727da030a274c2a501ae0a8a00bc0170ac5038627480e08aab3e8476981e120d9153e2dd926e8a9309542f884188a8b0fb413383fb071914de1f6857a8a430cb4297401780a2005a243c74b04910e3e119874b06690ad62e085b918f106661c785ff0bb60ad40cc873f1741075e2c0852080af461c02b82fd067e121c0eb8330890f0614115879321160a9c11989a91a0e1032153c185045649ec3c9405785fa015c2be918703ae0cc415385370c2e212c01a8bf506090a9e17e932b03b225d411982fd03ae1e5c3f387930fde22e4243857d07f2243c47684fb08521bc4327885b0e461c0c37a85f50d761cf20ebc3a92945015e15385a70a8a0a9c17e81850a6e185c18281d70682212c20e84690cc6267c142827b00ae3db22a2c2a703b216840d241d7830a075c11542a785fa06140ec8f5d034a0a9c2ff859e854f0bf40c28f5d054e14de19a83e905ea07ba153c1d9034a0bf40c28617006a0c141da82a70682022c8fc822a854f185c4258663054d14c62fb85528a5f06c42c745258bee2332290c3b3031630ba17ed18705f9147e0c2947509f50b1e7ab8ea7058b513ca2d42ad924a314c61d82ad187d08ee80f837d07ee08641f282c70522027c11d8341084e1bec991861708d60b1414942c7a03e0df41f281b1264611ac30b8293058e1fdc3d38b2e8a3b0ea437d93288a2f0d9c1824513822e0c22285d46b04a9140e1f1911089f70614a4844f9889e046424744ed81220efa272c6550db9138e142826689c30f2492c44dd85e21d2c16c44d7a22a099a26ac26718c208aa269c2d100e51346800854d1fed00260048e2c899f0024a4644cd80122a92265c00914e10c460048310898b002470944bb80125452257c0092a6112ae00494f6894700248bb44958012215a248c0092569123e0048aa2890f00244ce448580122afa235c00914c511a60048bba88a700245b0444f80122b2a21fc00913f910ee0048a6c88730024539442f80121d42214c0090b0d109e0048a78884b0024606442380122dd2210c00915c510660048c02882f00245f744158012306a206c00917a90f5e0048b78878b002459c43b78012301a1d7c00915f50e560048b70871b00245b5437d801228ea1bdc00915a90dde00489d086eb00245fe434b80122b9a1a2c00915d50d0e0048a908683002452b433f80122d5a19cc00917990cd60048bc4866300245e8432580122aca187c009175d0c260048b92860b00245c4430380122d2a17fc00917390bf60048b1685e3002459442d980122cf2164c00912750b0e0048b30857f002459a42bd801228a215cc00917650ade0048baa854b002458542a380122e92149c00914910a460048a14851b00245f4427d80122c8213bc00917e5099e0048be084ab0024605424d80122df2124c009182908f60048a80846f00245fb423380122f62111c06f1b61086e10d82b9057e310210dcc55056e377a10ac0bf02b25202043c717010d084639887330209083e7e489df1dd1082e1e39260834f217ca05419d80122cf46418c1a83373c1c7928f23064e3c7a0cac137013d033e004809101de2dac6038be107f6065406781b51789033e0048be1180e2dac00488ff17fa033c27b8b99180506560048091180e03bc5b58be11242302a077c0090122301c648800917c200240778c0b0d8227e45ce81658b56027627881828123002404e934302ca53dc0488b3915f6066c0ca8b35173228044bd419b80120654598847d124622ac4f78824832b00241f88c8b11fe2c840da8b16812300240b29343013a06541f685a529ee066c0d38c1101222e645ea409180121a9406e8091289606745d741a78012322c47f8bf30aba2f520cdc165268602740ca819b034e2e6400485b119ea321c5b7870310f62eea0d3c00907da16940d38b9916ad069e00486a501ba0244a258b4b033b1bc405c419b801253dc0cd819d0b6233d45b78be90cf62f320cec009191623fc2d88cf516de2eea0cdc00916e2322c47f8b610aba2d5a0cac009268606540cd8c1716ea00242d88cf516de2fbc33d8bd083370024a7b8009263a06745bc8bd50cf6066a0cec6fb031e13dc2f7863b129106560049343032a2de46088c171916066ea2e8c6117e506560048c8316ea) (ReplayFast.packedGroup 6 0x2544ca8917017e0e7a055c02103ee05e416080eb077a48ac95e80ab0ec1036e010807d077a0a6c36b4095826602ea043c5fb0a9e0ef4017402182f20b0403e835721ea11e423d856d0ace021c2df85d1042219542218447089619644868021124e43c40e691392ab604e4880896b01b62054529402182f211ec1ab80870422112c160807d21ea249c0bc847b06ae021c1088443089619541e785bf00fa43c40e6802120f624347424087a30e05e423c81090582159c2b6847b00fa0d5c87a8087088a129c04a81c902fe090c62b409580fa025487881cd245a038489c813901750426110919918e5021e0bc807d0212021c11a9199039a00841ad4235817605e4160835700fa43d44938133897e2652043c10902f20b0423d807d06ae025487a8087046a407c49384bf132a04ca11ac2cd00fa43c40e69139046a566409c8132846b556c1f3867f02823382084c2c102f211e42b6835700fa43d408485c121e607340b5816925d60d3c1a483e1046a25fc25486d6821305e40b582c102f211e42b6835700fa43d425f85c100fa43cc0e6802102120bac0b492eb069e0f8418d86d686b702ec081899486af05e4a1982c082f30b444f587bb2579021e160807d0c020d6c0bc808709860d5a0bcc60100fa2214318817903990d6e160860100fa07ec1d0835a873f05a476b80ba86b750cc87a42c1a3f60b021abc07d06ae0b3436d8dd109010d5e03e829b245655fc9c542c188f201f40fd82d1058248444f581d1289e0a6c454862508e61b5c6358760868311f49b4937a86030614162423b847602ea17dc01f06110bd69a7820a845302ec16c8345267e09541d283ed033a335c2d28233045208dc17a83bd043a146c2bd80c901ae202412487850d6608ac190817d24c629d217ac0bb080e09540ce83a5057a475410e42bd8b4a02e461890a90dfe0a4e0ed81a284530b6405d825519ae08cc1b480cd10121e14116857301921f020dac40b0c0a1b2c6c940bb836a02eca3d81b5017608a409982930cf611aa149d245021a46f40d6843b0652221408582050d7215d44b882930ae21c0c1cf4229817606d4a3d81b5087603764ba861881770bd41f4823d0c1e06d41a082f507d208f41ad87070176180c1fc82bd05221c0c2018217030a0ea430b829304d613ec3f187eb0fce095c3f787f9210622c40d6839905be0b84114828308d6037417d830106ae4c8c28e87370d920f2421386f10dde13040a4860686b706d4201834105ea0fa411e85f505220af41ad846b07fa0ea41fc826b09f61f8c99188b90fde0f2c39e883d07350d6e30b834105ea0fa411e829306be0b842fa828506b50fa64ba81b485eb18440da840b0c0a1d0c381810b0d72309c235834105ea01841f483fd8c2e0a4a1adc6c107fa230439e41b5836a4cfc30641b5836a04ca112cba3045506d60da84390c1a0af4112837d06b610ec1948217026217dc23e8119222a1e843c287fd28ba109c2d289a91e4602ec2a38c8686b70eec2d9835b068108960da843906fa0af423593bb0cf602ec4dc8340836b18e40da860908d506d615e86390c1a0df40da843b222a1e843c2945d084e08942d880ba836b0fec1dd8cfb06b602ec0da83408c77517485788248c731834308c23d267e183e3a5843a8c1b0af4148837d0c1a184431c876b0c1d18e621d89a90c331d2c11e4611884e310c3c9908b0c1e320c21d460f99f6469411e460d8c1a0fdc1be460d86fa0a44ac080ba8c17045406f4607a05a1cd481845fd850a09f22fcc2a506ce09f22f8c7d704a917b625d82a3054a0bfc2f5d08d113117a60988f1d0bcf045408b845280bf0e341ba805f05e1177605a813c8bb30cfc1b184528aff04dc2bf4503886650f210dc2eb08020f8c134910d0a06524c00c898527f6085410d83e112d223d22e7c9011109116627f870d0dfa11622e6c62718d1071e1de802d26ee02e414182690e561bc438181c70c99172608b82368b8b0da413e45bd874a16ee08b826682f705ec06345b7820e3b9c2bfc57f01ba0ce22dac00b0495048627880b30a2205a436d86dd024a04840c884808b5f0ca41b282951c3d16b686088ec8b530cfc80f82fc8b47037406c901f0729167e2fc85530e06564c557857d29c116560ec8227030a1dda2b0c7a10f461fcc1cc93ab0ea513f61fb82190ff20b7c97c43a1810e0ef42ce8711135d0d361b09510858b3a941628f5481cf061406a8f55069a3b9a068c40727ae0edc8de82550b4a039c068871d0ac1053e2d284071929024e04985df083210ec37d804d06f6062c1d483890fd620ec9e183b70bc20dd428e86a5066a0f9c3f1883521161a7c2dc8595071a0a6412a940b04ce24bc49340938b3e071417885bb029e178c20c94a328ba0e8c3c9879d117222dc1d4882506f61a7c04983b7053216748c882550e060fe49d6873c829f07142dc85dd029e0dd20e2c5ef0bea0edc14c8254829f0bc421d88990f2e1f9c3cc882f0f2620d406b814f076e0a642c98255281611f426f886704ce1cd420388ed06f60714890957b0925053e178843b11321e6441787830f261fbc45c879d01ae085c1bb84df1292219c27e86a30b46099c9d7840704aa424412b870707f253b408681ad0d761f840a783a10f6e307a2d1c83529664a6419788e28b3f10ec1c683f705e2167c2ee913b06e9))) (q (ReplayFast.packedGroup 6 0xc2c0cc84ff012614e429d865907aa017a041c3bb026e0a640fd8201074615c406382eb0126020c17881c304aa528c20c80d1071a32d41858199211e017c37f83d48537434c1d7429981760a440ec874b053200c429b8229100e422c0974299852207ec10091bd006202ec29b8807101200248458785115a0c2c68383af1132517411683950846079606481e4852307ec1d183bb05fe02c405d8031054a0a442e194a3056e13fc185821d237a4ebc181849519e90a461dd82ff016200c4152820704020e8ca5182b7283a0bfc15280bb19ae0c142f685710cf6087211ad0ff0469058e1fb8162813717dc04d428185d613620ccc59308b105ee09b817a8327064c0cc4209826e0822048c40f012100c62078030810731e4041404d826e0132137c3ed0d0508f62b486e883f31b2450d41eb87ee2c4a0f2c4e71831077e1fa832c838f0a7c52c41c38812224a0b0c3d1112102ae1f383508147309c2504025874a0e9c555401b803627da004d18713520a6400480250e22000405180bb0c02156c9d7835d0262179c1e380ab11be43c487a83971e1502ae0b0907b1e0e178418880ab0316108a0b0c1a501c23c1a012c0a3001202ec3008cfb0e2216740fc93af02c204c42f38025097630cc3918f251e32155c1598dbd083e3a22051ccfb001202ec0e1804d06f64eec14c89a904ce0e3420c86fb0145070e67d82f105320e4c1c64009a77600220bac38d06f607dc1784133890a10c41924009801204cc4d4859d0e2223fc0b0898906ba1c8c1e383d30162512435886d10b8d04ce0998299091e0a644d48423031627bc28e4133826605d422783b30bee26a420b911b0df6539a0bac009026623fc0e683108267002467d826719f60a641c689a906ba10641e383d30df6028c1bd816126a212ec99882f081470ea40d8818b299a2cba004c29919f6028c004838d04ce0cd410c82e11352058420c837b29661bec0c583a925a5002614c813302ea002419f81cd090900260ba8133053200244d489890d72070c44e848e83870d8429784230df6062c5234175814605861de8c3282670a6400480a308a611a44d483a5082e17dc37d8133089e16740e341338432446c0c587a11576291a051c1330b3a460c05180ff02c20c242ce871101621c8c9898eb682c3028c67d8299026615142ce91830e22262435c872301624c4c6c68303060a086408c834c814733ec14c82ff071a099c051833482670a6467d83bf0266156c14b82d482670c9417f8303061214bc07fc4cd08d20d94182408185d60f8c20083e080ab13dc1a0403f85e20dd41db8419026608b2002c005007e117c231805502d202ea002c45f21ba0d4c00286d680ab197402a808108be19f487088c50b2d001633e91eb01fe4acc25990dd06920d3c01f800500aa31cc32e867d02c2170c0ef8281062e1ab20b0c005038503fe0b0852901fe001402a8c73007e117c32e90dd06a60d3c140817503bf31cc040802b023e031405d81df0ba905d60ba83130dad05862a082cd08c6118422081e281ff11042308541059a118c29981e2807f117c2318995007e04dc02a8c730cfa020432e800502c202fc01581e501fe36cc0f584a70eb243820f5c5070a1201ec46a40ff80aa00fc0b081e501fe31920f2c137062245bc0ca915c83bf19f404085fb21c10586231845f1dad00fe22f84610a820b342318161007e07940ef80bd817a3f220f2c03f08be11842a082cd08c61554137814b20b207847cc41df8722075201fc16108be1184231823d03be3b5c01f839103d607947bd423d88be118c76b8461007e052c0f58fd0807f00fc0b0c45f08c626520a3c14702c2367201fc4610a820b3423181d5007e08f2137c541059a118c753423d87223a6a109c37506de0ce20f1c21303aa0c42072c0e5138d077e0f181eb03bd078e76a81e31d3d08ee0e884c51f3908d68fd91eb06a907de0c283f7036217dcac141c3894a05220dfc3d906f223920b0c14b028a3c0a092cb870b5a53942374069909601a409292452636058406ec37b0e960d12034c06918b24c6c092881f01b9058698d8069024a49140b083b704aa0ea4509949a82c301a462c81d90dbe4c6c0b08125248a101c1d6874b0b2a13745af82b5049207bc17b86a50f6a11fc35b89b12a390586090931b077e049420393d7103e316406ec161037e070c14e80ee817708ec21d874b047a02ec01880dd06fa0a440e685e508d507361f883b30a41037611d843b017600c406e41cb854a09ac19480851ae217f40e581348383035c433417fa926529a0bcc6ab0d861b6209cc3bf1d4d005e07989ff12de005c190413394461e4a084c1a501c20c447ab80eb876a0ecc17f40e1899e0d0c0c7842081b70ecc05583f1048204dc3a580db0cd600a4403830b21164eec09740db815617943a5836f07660fc410c85f727fa07bc21f81150f421e943d187a909e606c42a987650fe609243a98399129224b450194870d1e19b437086f90aa21c22055c3f101560454120840f03b204dc09883f1014a0da40d893fd0bee10b478587a504fa1d2c0e88765210a08dc4c4948f051902ae86f866a812b3c447cf84c91f41021e9a9808280fb17bc4a4402180420ef40438179004205ac16081c100fa05a4975826f01ca4f2495e40878582008404380db01560b0401081790176) (q (ReplayFast.packedGroup 6 0x24f41f3871d0e42458c0cd800081d302ec09885e71e0e3c9c78e87351e521c74390800103363c8c23681e71d11014626d84f109de139c05d803f06221ae4365805100a60dd41c6825500ef11f49fe85f50799014e06d81fc80a31b2c36286c9009613c427784e7017600fc18883a9001e1b4435c840700a60c2c0db949b04aa04b41f6890d05d6040c09282d9127a0f9c028895a80a7101c007803f0622180c4939091015a4bac16b82710b32084c42a86a5071d014602980ab037e0402025c4f109de139c36880770d9603a420386cb0d8a02ec01f83110752003c35c804b020604b4a4d830b0c06249c848804500a255d2096c25506de08ca081c0bb007e0c441d48321215609a413883e7124e0c2ca54949b05b1012e20386b9017600fc188804b02fe249c118822f06160a04a4d825506de08cc48680ab09360402074c17d017600fc18883a9020603a40bf83e719c209a41c287e3211604bc8d2810983fa0e32081c3a902060e3412a8335043207aa081c36f067e167c11940e987520c8410590ab04d20f9c1c287e3295213f41d74077817600fc18883a9001e029403b817f064203a4134817529521712074c321041609c40d091892976094a03bc0bb0b0605f401f8311075202941f380bb00ee0c8421b820b064609a42dc809305be0bb41c2836907da364c3f1931f08a501de05280bb007e03240748077036a04c42f38009098a0744785407780ee03f61b480c680ef099c12a940b034e20dc39a94ca80e7376444c4059826e117c224844122ba051a021c14309de003e12380430406128c09b8571001e4ba4753805900f201dc0948fbd1f020aac19281b1060501660218203094604dc00792e9041e02fc753817b0286139c1888103011619fc17f82b703163d5c1c8918f237a04b2007c137008605ec17b82030946050c007805900e63ba4107814508da11c47b782c71fca3f747f18cbf1f5101ce251843501fa012c0f18311021225142c886de80b3003c09b83e701f249ac1074043848e04dc2b8817b05d6080c2518143065204dc12d8f1d027e04ec7538ee908ce11c4921804324ce3f7c7f28fe31f0201cc02c86670a9a3ef422b84b52a95050e10191870946052c1238f1d02863f820a5d187048e080c15e8435230e128c0a542bd8406461c25183bf2931052e0a58fe0848f00fc1df414b8296136c4ca414b8296091c01f84a31d4d091e15e824706250af60a58ea70b4e0af2189c32b062200fc2d584db062632c4416872b0c4e002c0c6432b83b200941954313826e0c4ca9e432b8656076426d9499028610d478e432b82963a9a012c3a900490c4e2d38cb1105a1eec66c86c521520994a7a42bd807e128a123c455096e3362106c10705d631da101d187007d03d628b830906da11a202fc2fd06da0a9201fd33f00be12541de805f040600fc2d580f502fa0134133838d02260fec255820d035a091c3d087a30ea61fcc19589290e55080e01f805f092a04dc1d283bd0bd103d602f8495009a16ac01f80f506d209f41d28cab061a1bc413483bd0cc103d6026838d09aa0bc202fc137009a00fc02f830b04060e3417885f31a0e0fdc3d087a70f0a230c44c837501ea2dbc18d8255066a2fac39e4203826e017c185803f0b560dc410180f581ea19ec0bd420383fa463c1de9465190d017e2d5800900be0dbc1b88203231e07bc05c83bd0dfe1bf414e81a2840701340cec74b0339017e004803f009a0e34178825500be1064a4f945c80bf0134178803f071a16ac02f93fd0f421e149e6822d04560cd4064817d0d660c8453a820b24c60ef415e41278086011c270403fa30e4cfc01f8137014a15c41de812711a20812093c12706d2095410186c1026e00fc0528571032a0bc41de831306161674441878b04e607b2189d4ed117a1e14a2e8ca70831080e09b803f014a06541b482f10b06186c44c4127807e099c063c74b046d00fe8c380c68023309c12a82f1080e0dd444c8799105e17d46a78011057a0cd2008c37505e2035c44c8799042e00fc890859d0021031e09b84070d2e16ac99f8c270616049c0bd82eb046a0c4c12d812900064cfc06382032456000418d8371231d0c6e3838254840718cc10e40c78006080c06390f70c5a0872189c697267e049c0bd8137061616ac34b840705d608d4613933f09763f7c7f1854d0a963e04000922b21661b249114127984e16ac34b83bd024e289c9114127877a16ac09383130152098c47343138d2e309c2d5855e85eb52842eb42d590c248fa160d1ad08ad0ad602b848485671cb4395818d0db50abe39b88ab116a422c8418c431c6a0a6214ec2450e550a668c38422852311e42958474840f0bfc192830f00520c0a100c453005209da0fdc4150e9610620ccc0b1055d06363718672809346f40858971248a08f4024414f87a651a4105414d9e023b842a68efe821f461c00140d187a60f1c17a40c789a23e22001c003010702c405d4003852204dc14c83bb018e0cd40018d7104ce05cc92d887880070eec09b8299018e0cd404181fb040e0e8c042804d02e6496c01a837505e203541bb81d90b1e06340c78419029e0e340a68fb11efa043c00181bd0b11031e04183bb026e0a641488085018e138c6c140c781060eec09b829903f6081c100804d05e204dc7aa8f7f031e1064068838d037a) (ReplayFast.packedGroup 6 0x342a01ec29f00020ca401e8fd31d4a3eec89e8688807b24dc17582f7053e000427382cd051e3e9c0448ce10d6245b42288102807702ec1d482db05ba00ec94681910daa1b14055403b81760294442803b0b76032a01dc3a50e96172479c400d89e213bc05d800100ce11b4233800d014202b42388101053e42a4395872d007a09cc167878b0a1a177c02080a5040a019436a8191053a08fc18581bb029a0444344888921ae00ec79d85bd20a900ee321803b0879044682d85bd1e8101960c691b305de0724249404186b2068a01ed16b144e09b2006c0a1015a065417b829f09a60b4c7d3808904ba05b401e90491e8241948308065067a01043d5800d10fe0444646403d8d122224443910710fe0cf479d905d007a410a081cfd31f9612c434440678002019c277800109e202ec273810309de000427880bb02c23c6c2dd83a528e5058651385ab077a42a424682928203000427884ef0176139c1f3810100ce05842ee831526e905861f380bb02070c44752813d02fe3d5407081e70b4209d2033c29f016a11b42388467015a3f2c7e88fcd1fa63c6c03388af0cce221c90591311eaa115c8c4854d1efd040627384ef07ce0a7c00084f10176136c0868101010a11b42388467042a3f2c7e88fcd1dce05547e9803b0c8622bc333878111120f7c45690d70ede1cda080c10106520f9c277829f000213c42738103077a3f4c75281250d124bac443894f1f75040e16d82dd25d60c5c36a410187ce13bc00084e709e20294a5d93e902061b54085831709ba040405a937482070f9c27884e727d24574a5d800109de1b449758103016a11b40808fcb1faa3b9c24c82c2820713c42778001014a0f9c27382db077a040402584dc820352fc18840c18e4a1cac2d08700814b02ec03bc1310bce3c6a007c10106090006277800109ce13c405d803f062202941b4800f01b6114c08580fc801f13bc05284f10176103c007836f00ee0004273803f0622029c36a80c103de036c085833e818302ec1f382eb0146036c0fe840718620f7200fd01f0802007c06040a582c201dc052901f044e13bc00084e709e202ec01f831109b60ea4081817b0802065c1ca85a908fa168c9874197843206c49fe83f70ac105ee01f83110bb24ff40ef87a1051a2294234410389e213bc273800100ee089c052901f02c2040c27884e709de02ec01f8311075213bc27880bb00ee407c000801f0bce04c401f86d50d621aac1dc89ab098a0744788401f87ca100400f893f22a1040e05d803f06220ea40bd81b127fa0fdc0ef87a10f461f9441587f3070e040c1cc828305420bec18241618de201dc052901f09de13c4113800109ce02ec01f83110df6058418585ef0336065c4b08298832f1bc40cb419b8bde02ec01f8311075205ec08a911b196a154c29687a10e060a0c4158103127208cc00f84ca82f702ec0a5817b080203020cbc3a9196a154c38189390e46168420a416189ce13c427780bb007e0c443788077014a407c113800102c2166436a87230e060914298817b86060db42d441618de2255c052c4ef09e201dc00084e7017600fc188800f06ea0ddc049829f02c21bc437d86f90dea10642d0817b04aa17d40cd830b211e067c0cb84ff0daa1c8c3818553071a0914389870d014a4fbc17987ec83370ea4a4d94f1121e1aec3f887db1056353c1b9417b8012042c185838d0e4617bc2ac416189de13c427380bb000200fc188817b02c21b520bdc4ef09ce13c405d803f06220ea41ba847d00ee000426d82550daa1a7c287873704d222ac4598835105e502c6a7849f04ce0cd406483e72219058634f8737021622ac651838c80ef13bc03b84f1017600fc00084e7024b02ec18886d50d3e051c4ba8009098a049406d8174824b0e341d783ed0249051e26e932b0f3220bc0a3874b038209220a3c1c106e9050e05d803f0622050c15182c3043652a209dc57f007e0c44124833905860fe428f82f9147101de27884ef09ce01da074c0bb0262179c7854077817600fc18881470276050a000c4f109de02ec00080770d9605eca8380f480ef136c27784e709e202ec35c80e902c201dc0bdc617000101de03b814b88a60d9c181407782960d9c1468077046d058600084f109de139c154814681f303e4862414b82960a8a07cc3e5121a0bac07c8081063e09fc0b086232a05052e03b82b8828f02ec9a58617027d051680f824104fa0d8c2d4414381760a341b38617054504ee05d813b0176185c2fc413b830a08ac3cc882f027503a600086170002100c074841a827f00fc188857f00be08b43cc882f02060ce409dc5ad025f1cd40e0410386da04066a782a281d3139c27884ef017600fc1888001203e1b441f181070afe017c0c28ef100ae3b74983830680a3036c229404b8da225c4442820504e6530c38e82d708da197a000c4f109de139c05d803f06221b441d4804b00a203a44ba800101fa16ea000c0bb007e0c4435c83a9025e0294007800103aa3c7439680ad29760402000c0bb007e0c4435c83a9025e0294007800129764fa4081412f817616642d0830b0a92526c2c24103a5d60a7c08087232366150c0818735201221547e18f6120060e0c23682d30cd2482c7d541039ec64014805818b05aa10a2080c6f10b5a13741f39163044615da000cf071e4e061439a84dd1e52)))) (q (q (ReplayFast.packedGroup 6 0x172c2128311016a0ef4a06943d00b202f200cc0bb001a006401f801f097617b401e8375019a201c404908b0f0a434c1168395014a0a343a58089018500f605d8019007e000400f84df08fa035c44c87990f0620bc0ab849d010a140a00fc00d003202ec17882c3054a0ec426f803f0002007c0879056803f0004a06943d0a82498c48c4019801a0c4405d80eb0086003e1df8fc8801b4cfc05d800106221b7434f800f001a0064161801d89be3f3a00cc03d0175003e151807305490036000800d083a0e8c36e869f062202ec007934b0bf1003e05d932b1bb2050a006c0bb027e0102000c4e700a60c4427784f10176012c053840f001a000426d8019203e0f9400f840122a200741d1806301160c0c00784fd1051018e0238fa70c16037c0aa83f703624bfa023d3892626496c766401f862202ec26d85e702623d0400f808b1d1a11b42388467248635c479d8f3f1e7a3c3c7998be50a9a199c03682c0803f0a8c18183090ba6004a00ed01f003e1b4407c40198096139c029831109de13c400680010176010400c80c909d2022c1f1939b07a6034475280470639006602584f109de139c000800d00a6010405d84db003209049cd83eb080217dc2f3890a80330c4405d8ee7205600640bf9493003a022c15182a5060601fc201810d041a144a00ec3111d96055c74c878101c2061441585a10586166c764801d08660c9c0e984770ade3b42029d33f009713c427784e70002003401a804b043e02ec26d804d062203ac032806307ce0bac0518053080e0efc1f68413231e2034045878302aa3b14086921880a7014c05d406389de139c27880bb0002003401a804b009a0c44075806500f2018c40684db00cd01e618886cb01d62c149dd8c271f4e0c2c01480de80c7104c8c781ef07e6018c1244067862202ec3c1882f001e022c0ab81ef01b2121a032c4ef09e202ec000807709ce00d427884ef017601341888001001a012c26d806505460a34033808b022e3712032c00d09de13c427380350176013418880eb0002012c032808b06120fbc2098807106a1fbca0582b912e21c0c00487bd0615019600684ef09e2139c01a80bb009a0c44075800100ca0efc7624065801a13bc27884e7006a02ec02683110002012c9048065022e1d2c922823680cb03ac1df8f38809702ec26d82ff06ea0134188808b009616ec13381550efe422c41a87ef09ae502c1c6825512e21c0c0ae404b85fe02ec045804d00960e3408a8ea527c23c6a025c0bb0096101c17f80bb01160ed4026821f1b963b1403283e705d648641f0812725d1019617f833524b60b2a025c04d077d00d6006800109ce13bc278804b00ca0e8c03c8035014202a420983f107e60e546138248815313c427784e700020034025803501420b0c03c80bb100e2024845878521a60e5411680a58afe442424340a1854601e41468067100e422c88a83950e961e44044c881049100d627884ef09ce0004006804b00ca01e41d180bb01120a9401a827d0c26201c84588350536502c16c89710e06030a01ac4ef09e202ec000800d09ce012c0328079011200d417e82a50a6e201c845829b22121372044c0bb074617aa03cc0bb09b60bfc1ba82f10112035c03c87e105d6043408a838d080e061c1aa86c9257a094a044c335006a0dd203cc0bb00f216ec3f04079817601e43c18153021a179c04480a110121e1444c811705190286033841325321632044d2450b0d01e63cc880d1132019e309828c80cb13bc006800109763f22025c4ef001a0004273831101d63f2400683be807b022c180400d89e213bc273803d001a0004020c5b7017500f627784e709e202ec00686170002136c01e833506ea054406c8d4f08fa09a4987882910661bc41bf86fb0fde1e1c3e5841902ae33e42d0808507821c8c16b870305060e6a01ec4e709de13c405d800d0c2e08241888001005600241858311007a1314322403d8af225c2015c74b03de09246a783b310662044a17400d8c2e0032009c689085e21a4446400d89ce13c42778101001a00ac01e82eb025200ec009893701520aec3688124807b00f427784f10202139c4c2802b05d60034000913900824a24a6092bf069e35441f0404186224bc47528f7f098a07845b9403d80560034080800109e2139c05a80ad00de0c441d4803b22ae44341698fc880770bac20382431862525439d81db125500ae006810109de139c27894bb27d200ec05a847100de00ac4c78577017e1b44358831d05a61e2c0ff81248077003427893e9297613bc00080a5020202ec2738041007a00eca60837b06ea0ddc1338255038a022416b83a908fa502c8c08289051609a441b876507860b9c17487e510c60e1c1c281710c3a06243af404189e213bc00080a50096042a01ec4ef0e960fb400684f127d252ec08080010176139c01d82d729820e9413483110b96137403280cd1a16032440486fb0fca10541c285df284500ee975807911b61b5487a802b131e1ac431580bf063a0b34060400d820213bc00084f10176139c0338195062200341d4803b007a029402082d70506221413780890e96104c0328237100e032408b87cd223d02261ba85f104cd01060808067001a13c4277800109ce02ec0ca8311007600f402040658e96104c124884f046d0106134813d1e3606442dd8fd50e6a) (q (ReplayFast.packedGroup 6 0xcfc1eb82e1053216044f1406f84ee105c0eb845280d70024011873900d60024048800700464cfc1c684192a720eda02ac0af00050126024805500e601bc01180090cf6012439c804b00aa1514262807100f61ce402584c507ae2fb490e88a280f717dc0c58c2c80e301540248739009619ec01182990832073420b406f804619ec02a80490e72012c47f800903a21314498806f01e601c47bf83650a2224d2038c277082e114c41f828c80df0024011873900d7012c0e884c5034a133c7a4405580921ce4025867b004600240e884c52a3618a466794b7000e069426782971e9a48ec6338f4b055624d2024c62f267e002433d80ce804b05e45a286da804700944ba91bd035a49140118025017600fc302840b0442309c4b88d930e0608f4062806b28c2024a012d245023a25c48de823d02161b0c30282210e5e00940908016804b2efc2444023816e2efc80f860504421cbc2f18048802f008c00b901f004a128c02a9085013e003a02ec05d064901ae39786050ba90176135848480ab005c011802500aa407c1df4055802e178484280f1203e008c05d8043004a3f247d380eb026605ca012d01f0c6a013405d402380ba005e80f80170046021c2ff85db00d6064c80e907b01da038c13180d28047005c80f807b0412008c04f80ba8047005c80f8209017601a403f868108ca353401180251faa015419c833108d2103427b8613102201f202ac6a50aba0a32012d3891f4e023c2e7912e80470a8c15b8305061e17bc37d8054802f461c80f8017008600941884017802e008a012c0eb001d008e80f83bf004a3f2200bc017230e02ea00bc01701e6027c011807104b1008e00b80f300de0214076809f01c6008c03891ee8047176c83d831904a2008a04fc069014501be00b806f01e601a404f80a381fe01fa04fd01f0bb6027c051406fa03e02ec03780a3804a04e200bd187203e005c05d804312ea00047e78045803a1d2c00f40178622407c0348045002e03ac03f80ff001d01162ff85db260240745d083c7023a0c64022936a813f10d40af825923de07d483d407182b61452037c06f00e20ac4933901c80df17fc8f7825700de0f1c935409b8bbe45b424b408f84d607ba044c23304d60ae203fd01f00d20bfc19a826706be05cc7d380f12626496c98185df190a1bec20c407b813e005e842901f0f1e0c4403d8017043901ee034878f01e6158ca9d901f002e237c14a83bf01d605f403d841909c61bec28e90510d3e141203dc74b0b5e08da02fc185000d016e36d807b08e9011e02d808e806b187c320402d81fe099c19a835f05fd001e02f83af005a011c17e800709ba00241e281bd11fe00241e2804705fa19ec13e805f075e00b400382c3013600d446484f70c4e05e43638c9b057d017e02382fd000e137401a8cea805b001c26e80070176011c17e82f1074a002433d83c504fa046c1b483af019a22144b88975040a201c38185750fde05741524005805a4ddc23c800508f5011e003804700121372023c047075e12ac00382f1078a017c1d294d10aba1c0c43d827c80db02ec030c8c9039e01ec5d4405f800e1372023c00705ee13740038bc8802b08641fa88bd117e230c3a987f30f4e0e6419b8694800f001c05d804704fa01a41d785f7000e02ec023827d00d20ebc1fb84ab0802005417e82c9267e0d0c1d481b10aa6446c27e87030f421e8c3f1887b0ea61fcc16c82e505c60e64382805f0c2e0a9202fc3a904d6216414383850c3a06240c0875e808f001c05d801505fa0ca40304015a67e0d0ca3d83af07524d2c13e801505b2011c0ef82a507723f22023c3af00da2a348d24015a69609f4a5b800928f60a941e28027075d001e003934b083a0eec1a182fd07720a9402f808b04d6011c7d3400780fe0ebca3d807f075e09f417e814505c24cfc1a1801505b24b741d4814505fa100c13e83f5026e1f3c3e894d30fe6372448783b9000e0a940e5890324ad00561fa8605217a25c435c86c31bba045c381917d05861f4452a87f3002a1ef41e2407fa67e09f40898241026e0d0c03683a903be3dfc0958f1a80c3018413e82f70c2e0a9413d8a6e80c309f403f810b12e21ae4381806102420a9203fc27d075e0464170800902c60f1203cc0010db901ce1d283a906f501b60d883ae80cf019418884eb230901960338485069601b4032844e80db012c490848f203e1e241a1406580da02ec032901f0686035430b8485064a09ac1b68fa723163b9a032c06d00ce0194247406d88020d2c02587070bde0c449be80690956123c26288c90d724224401938f021a51da033c4f30621019605d8485048213140e886171efe0db419240638a32259caa840598e72014e020804b27020c42025c04b0082014c2428059089e0b842478009069613e40b14059890a0c44645840900120d2c24780bb00b21b343658617022a36a416f816280b302ec004834b091e1a341bd40538082012c33d80090696123c2278053080a16c41bd4053862223fc22780bb0262014ca5b8325244223a2029c48f0176044c475837a809701041888bbf12e901068c38344807b0f1c8eb401f89be0dd200ec4df049100660008019003e007405d401f8176035c01f8311030a137c7ad817f1dd9006605d83750032084c2c1867b090d006605d801906ea00042b283ed1906) (ReplayFast.packedGroup 6 0x3f249ce810f0c65006e00f80030176006425e8017000e0004034831128f612ec1df8ceb0b0e06142e58f7309c6006c75e401f800602ec00c84bd002e001c034830907ea007418885cb28f60bfa00ec017000e000c05d8069267e033c25d8c9329460ada00cc017000602ec0008069003a00b400c80ef0fba122c7d381730e96022200cc003017601a400e802d09760efc00c81c700ba000c05d8069005a005c003817307da172a00ed33f000602ec000848b002e10741d182b5002e001c00c8003017601a4537826b2952113a00cc0030176005c003821700d20c14184832505c252b2008cc5f0a0231c2006d34d0db9000e001801128f6000c30b8019007e004400e800c8033000c00f933f00310046001933f0022000c09b804b00be007c01383e3264600ac181814b01160b12015c0110096001c001802726561e4c84583e308360fac6b44027803e0044003804b0006006407a840126561e4c02b83a906da13f4181401f8c2e000a00ec003238a0f2c00c81c301e90066008804b00be001c09b80e7058a022c18240118006407c00885e7026e04c499f8617009600640008ed7248619e200cc0030c2e407c00885e7026e04c40a58f1a80230aa4001c01d009600ac00c82ff026e00440018085000250f40dc92630fb1000e00e804b003212ec0218fc900063a9200ec02b003a0e3400c84bb002e0bfc09b81d90116017c1df82c6803b00ac013825507fe04dc0088d690f421e14456801f009a001c89d822b045a00741ba401f826e00ac013825507fe35a43d0878500320bfc04980110096128c045932b000e00ec000801f1d5600c49fb8fe0807700ac09b802704aa0ffc6b487a10f0a4cac02c8006806308e483d83e72319009e015813700320bfc004830b004e4d844708266805700641f6802b008612ec2098807211600c412081f080630064021802b07da04dc3a581fd002e0104114402b80120fb400c81370022010c25d841310121e140158017184e08140d5800712ea1bfc44c822b0b4a1cb40be810f0a7a11e422680a08057006425d8009026e00ac0038031077e1314a1a402b803204dc004830b00860fb425d8413100e422c0088d07101222b43c28899045608b41ca801d82fa079200cc01d003204dc4ba800c803304dc00885a1026e0074025803b0002006401586dd0db601d426281d101d23e146e8804480eb1a7c09b80010022002412281470e46311c1f386fd22c60cca015c03b0002007403a800b005501d609b8001003a13140e880e91f0a37441c7801f06de3dfa00cc1370076000400e80110c42006401a802b826e012c008800909fe00ac3a580932aae01e201dc1370022007401d87230de201d402585ad000d00ee01d894304c2120c37b403b800211040d7401d826e00442d280b90de2013400380790d3e1cdc45a9083044900660008626801b00340038017203e01cc09b801100960064403801d0002023c04f874b005603f462383e70b9a00ec36d840701220bac315873106aa256c1858235127e05dc0db8094813f0034003901f0032007409b8001105201cc008804b06ea353c19a84c704aa04dc18593b32935023e80f8001019a007c7e7401d801a023c0034019826e0034003901f002220d43f7801904aa027c11b836900ea000400e8fce813f407c12a83ed00e6012c09b840701220c2c2f781b707320a0c04f801d049211f401582eb04be42ca015c02b04a9027e09b8058812304dc80f8011009601d480f8255026e0044263802b825a00aa00cc7ef001a001c025890f0031023e09b901f00b301d40084019826e407c0088963061500360258137042e089c0c2932b075232ac18687932946003400c8059071e335c12a83f90ff20be4073405989ce1fbc45c86f100961b6c35c80590112258420a4059826e243c1fc85f50e7a0c2c38189588033012c9958799105e0ea40c28cab044e04dc2bf81071dce04bc09d400d844e04dc27980190c2e003200cc137044e0062025c059068a1d2c1bd8001062214d430b8485064a548c025408780160aca03fd08b07ee347203ec5a9044e015a03dc0fb071d01de184823728f6327c229407187ee12bc1c6406b8df6209428788b104d21f9c9bb838903160c42033cd09046d01460d8838c8097017466840418b96001a011c18504561e14404866b231e0d9406340118022012c02080230e961052020c74b0082014a025c01108320dec020c18b0a3a1a7c03c4011808202ec026800700ce014420c94a3074612ec025830b0da60042033c0bb009a001c028841928ba063c37d879729461f9c1d184bb0716012c13481ed0615014605d804d00460672025c4f728ba1e5c422818f0df6148c21980011a91010605d80230082042401181fb00460674003945d0f26422c011850a8083010420c86fb004602ec026837b031609541c68073299a4692020c0bb009a008c0fe80bb0046036c3a580408047019c024802300e2000405d80090e72012c6e881310bce01ac78d836900a101c600080490176008c01f8dd100ed019e024840f0176002439c9507238a0f9499f806701c2069402b8f5506da004c7af406f9ba21b6c00594cf168901260048061009101ae1c68419076e099c0d986fb29ae308459740498e72012c035951b0092002401189cb0a8a01bc498838d0a4a1062037c06f039a))) (q (ReplayFast.packedGroup 6 0x3c464401194de1032007c00301764cfc0058005002e1ae40078065098a10741d18011002629ac00380770922006c00c8c9f07ad006614280188037005c12689cf085900668bc94ec8027001435c800f083a0e8c008800b26be000400d4011802e0c0c15c8a7d061d003e00780790016162c03c824512b2000c05d8a6b000e01e41f186b10d3e001400086f10e6e22d4841822d01920044a7a83470522053c9cd4011801646c2007c00301764df499f800b000a1af447f800f089e0c945378484801f001c0058005001e004403e8c9f04650046003801714de09ac0338452801f005c18182a70571002e00180bb13d2000434f8dd1002a4cfc1548007001e0194005818504561bc4939400b8002374400a933f001e019400b84c50552001c1d48cdf0afa004c0078003017600046e880150d3e00dc46487bb002200d4005872304221adc0d486eb0101004e0008dd1002a4cfc007806507520062007c0011ba200541548007267e1a7c00986db00161b24007401380021b6c00983a30032164c28685430002374400a82a9000e4cfc20786b90d261c8c381824b12861394188853d08f605f4042822b0f261e5c45c845d03e610a442e88c7085e17d41fc873c803300046e88015267e0aa4070800704561e4c34f879d116e006420080170a3a13f414c4019904a1082009c0011ba2107400a400f802e1bc413282af0c761082002c005081e01e400180bb02ca000400780490012059c005826500260064082801f0e3e00d200fc00301760594002840f001e00040058167112a012200cc003017600040b28005081e003c005804902ce1c2c44a401380de1c2c39240058c2e000c05d8165053e000400b838d06f60014039821900461ce40048dd104ce2cbc32880130475005600280030176005400f8019000200841c080070162000c05d816902d60434064876703d100860028003017600540b2918f075600041c7836b1f9201540b5918b00f5007e00f80048033001400c801f802e07f200cc00301760004002801504321d2c11b8165231e04d41c78627175223244f491b1068d001600180bb0002005c1c68005076e007c00a8165003234b4086839f000602ec05880148033005c1c68005076e06f418d80190f461fcc25d839c800b005400180bb0b3a027400a801f000a00040038419000602ec25d82f5019202c40b54005800602ec000800500622ea422d802102dd001600180bb00560014058859d0002009c2b5800b28662252013c003175202ea002c003017600042ce8031000a000c05d80310b3a0bfc01782ad00c6167466584490332149c013871d27a100c600180828057000c01580ba805f13fc01780388057423c2dc859d0a7a00042238449004e16d48d440278162000448b8021a5de073a00fc015000602ec00f802109721062010c01f002a006400b8003017600042ce818309761bec010838126a203cc62440218006005c1c6821901760cd40b9848b0a1e02643fd401f802a0076001806c802b005c007838d04aa000c05d8001002a1b7400586db0d7202cc00e83b70b3250cc23d847902d214444de804f09ca0d1c0a0811f04961bf41ed401d901e422200ac015043a000c05d8001001e095436e86db003a187c32b80211176007a010c1692422007e1df842a803b000c05d80010db61b741bd8023002e0e3400e8b2f0d2a099c08681a916be18dc4c8401d8f4e230c3d088ad00021b7436d869f0d7253b41db801d104a106200ec593077e021a00ac00f002e05d2007c0010dba005c00780070e9607f40fb8344801f1a7c000800f0032005c00a84110e9607f400e838f068a08642fb87a10f520dac1b082b9046e002c00f82490d6e2524272865309ea000c05d806b157607ec0be853e803f000c05d80010db61b2445685f704321a7c00c81490aa620943818abb03f605f48ac83c91039005634f86b30622005400b874b03fa073411b4015800602ec007812304d200743d087e5115a1044412838503f605f42ef84ac801f000400a82550bea005c1c6837b0db61ae40078019234a1ebc3d383b711861cf4381808c802b1d2c00f83ad0689003e01083a3001e0064001801701761b7434f86db0d72007c12a837b071a05d401185f5293608641db80150e7a1c0c01386950f421e943f288ad0ea61f4c41282df03f6164c39181f90de2099c1c3917d04d224741c7402786f61b6c35c825529360edc2fa8017071a1b7434f811904ce46943d088ad104a07ec2c981f8802b005c1c68255000602ec45e88c3002a22b43d38267104a093c0fd810d007a32cc04d4023802e0142010c017004607442cc80208047003c1668fa705a2005c08480dd001e0a7c00181b11f3a3a7401986890db6223c9758771008e3c3a00fc0191b1e007600b874b03fa38d41a2400f8946003a00dc6dd0c664bec897401980e2005e00b8003024202ea00bc019003a51ec00180bb097a0c4400b8007000201a467585870036008c17f401b80320074a3d8003017601a40008ceb0b0e12ec25e83110036005c00382170046099c12a94ad065e4594a5183b7003e274c20c401f803a0064a3d83bf0976000c05d84bd0622005c0038c8904d252a200ec019002e000c05d8069267e033c9ee801d27ae4e741e3863302b2053a00dc017000602ec034801f00364cfc06793dd0976) (q (ReplayFast.packedGroup 3 0x440078005000602ec0008017002a012400481790c4e077400986fd22b20f6c1e483d9024e0034072891d0e4a025c27681748027189c0124011800a003c005802d000602ec00080170026006c39c8009003a128c029801904020044632827924b6016c4af4011802e3e9c06f80290021007600d80090039006e00780148033004c007800b000a0004133833514de4e2436e4013800a003c10e8005001e000c005802d01760024030800f000a005c2518206801f000c05d800f0092004c314800102f2189c64d4013800a003ca8d8007002e12ac005933f0e72014c66781f708a601f406f818505c2227a007c0030176) (ReplayFast.packedGroup 2 0x2001430a8002800b169c001c0030012002c3194003803a004400180bb000200240b580f70622005c0798007019200340868005060608b403f87928017000c05d8001001205ac006800b000a25e445d847508f20cec36b400d8012000c5b180ba8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40648 : (runProg 6 (evenMask 217) (s40648,get4 s40648 0) p40648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  intro h16 h26 h27 h39 h46 h62 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u25 := (R u29 (R u27 (R u26 Z1255 26) 27) 29)
  have good : Claims4 f s40648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R (R Z7468 u16 16) u80 80) u116 116),(R u1 Z3 1)⟩,⟨Z605,Z4707,Z605,Z605⟩,⟨(R u93 Z1581 93),Z5732,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z6516,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z934 u90 90),Z4897,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6058,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6694,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z294,Z4064,Z294,Z294⟩,⟨Z1105,Z5074,Z1105,Z1105⟩,⟨(R u109 Z2115 109),Z6202,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6975 u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u26 Z462 26),Z4292,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1323 26),Z5316,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2246,Z6349,Z2246,Z2246⟩,⟨Z3393,(R (R Z7296 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z7498,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4757,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1659,Z5942,Z1659,Z1659⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3852,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z990,Z4931,Z990,Z990⟩,⟨(R Z1949 u46 46),Z6090,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2742 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,⟨(R Z1144 u88 88),Z5110,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2159 u46 46),(R Z6246 u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3094 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z506 u90 90),Z4351,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u27 (R Z1386 u25 25) 27),Z5383,(R u27 (R Z1386 u25 25) 27),(R u27 (R Z1386 u25 25) 27)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z6401 u88 88),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3462,Z7345,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R Z7567 u88 88),(R u1 Z45 1)⟩,⟨Z724,Z4785,Z724,Z724⟩,⟨(R u100 Z1749 100),(R Z5984 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2524 49),Z6586,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1006,Z4965,Z1006,Z1006⟩,⟨Z1975,(R Z6124 u88 88),Z1975,Z1975⟩,⟨(R u39 Z2807 39),Z6811,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z360,Z4172,Z360,Z360⟩,⟨Z1170,Z5194,Z1170,Z1170⟩,⟨Z2188,Z6284,Z2188,Z2188⟩,⟨(R Z3259 u128 128),(R (R Z7112 u88 88) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z542,Z4520,Z542,Z542⟩,⟨(R u29 Z1474 29),Z5457,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3512,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3730,(R (R Z7646 u88 88) u116 116),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4820,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1846 100),Z6020,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2575,Z6638,Z2575,Z2575⟩⟩,⟨⟨Z270,Z4007,Z270,Z270⟩,⟨(R u29 Z1044 29),Z5036,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2039 39),Z6158,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u49 Z2907 49),(R Z6920 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4232,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1203,Z5230,Z1203,Z1203⟩,⟨Z2223,(R (R Z6316 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3328,(R (R Z7197 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z574,Z4602,Z574,Z574⟩,⟨(R u93 Z1499 93),Z5537,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),(R Z6474 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3551,(R (R Z7436 u16 16) u80 80),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R (R (R Z7474 u16 16) u80 80) u116 116),(R u1 Z10 1)⟩,⟨(R Z612 u80 80),Z4735,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1594 93),Z5742,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u64 Z2441 64),Z6528,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z147,Z3794,Z147,Z147⟩,⟨(R u27 Z953 27),Z4907,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1920 u103 103),Z6066,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z6733 u16 16) u80 80),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z298,Z4079,Z298,Z298⟩,⟨Z1114,Z5082,Z1114,Z1114⟩,⟨(R u109 Z2128 109),(R Z6212 u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3020 u60 60),(R Z7041 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u26 Z473 26),Z4309,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R u26 (R Z1330 u25 25) 26) u30 30),Z5322,(R (R u26 (R Z1330 u25 25) 26) u30 30),(R (R u26 (R Z1330 u25 25) 26) u30 30)⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6354 u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3413,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7505 u88 88),(R u65 Z32 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z4763,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5960,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6560,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z994,Z4938,Z994,Z994⟩,⟨Z1960,Z6102,Z1960,Z1960⟩,⟨(R u120 Z2763 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z343,Z4136,Z343,Z343⟩,⟨Z1148,Z5143,Z1148,Z1148⟩,⟨Z2171,Z6254,Z2171,Z2171⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7079 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R Z510 u90 90),Z4368,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u27 (R u26 Z1416 26) 27),Z5397,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R u124 Z2287 124),Z6410,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3467,(R (R Z7400 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R (R Z7572 u88 88) u116 116),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z4794,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u100 Z1753 100),Z5992,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2528 49),Z6593,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3890,Z247,Z247⟩,⟨Z1010,Z4973,Z1010,Z1010⟩,⟨(R u39 Z1984 39),Z6134,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2820 120),(R Z6822 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z369,Z4194,Z369,Z369⟩,⟨Z1186,Z5202,Z1186,Z1186⟩,⟨Z2193,(R (R Z6298 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7173 u16 16) u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z551,Z4529,Z551,Z551⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z6449 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3533,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R (R Z7667 u88 88) u116 116),(R u1 Z102 1)⟩,⟨Z883,Z4852,Z883,Z883⟩,⟨(R u100 Z1853 100),Z6034,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2579 49),Z6648,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z4024,Z281,Z281⟩,⟨(R u29 Z1057 29),Z5046,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z2069 100),Z6172,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u113 Z2933 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4251,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1209,Z5262,Z1209,Z1209⟩,⟨Z2231,(R (R Z6322 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3339,(R Z7203 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z581,Z4620,Z581,Z581⟩,⟨(R (R Z1552 u90 90) u126 126),Z5554,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6482 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3568,(R (R Z7442 u16 16) u80 80),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R Z7484 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4744,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u64 Z1624 64),Z5802,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6537,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z165 u36 36),Z3800,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z969,Z4916,Z969,Z969⟩,⟨Z1931,Z6074,Z1931,Z1931⟩,⟨(R Z2705 u61 61),Z6741,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z303,Z4096,Z303,Z303⟩,⟨(R Z1121 u30 30),Z5091,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2144,Z6224,Z2144,Z2144⟩,⟨(R u124 Z3031 124),Z7057,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z481,Z4314,Z481,Z481⟩,⟨(R u27 Z1369 27),Z5334,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u100 Z2270 100),Z6368,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3439,Z7307,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7509 u88 88),(R u1 Z37 1)⟩,⟨Z715,Z4770,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6570,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3876,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z998,Z4946,Z998,Z998⟩,⟨Z1966,Z6108,Z1966,Z1966⟩,⟨(R u120 Z2773 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4156,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1154,Z5160,Z1154,Z1154⟩,⟨Z2179,Z6262,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7088,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u27 Z518 27),Z4388,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u26 Z1424 26),Z5407,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3495,(R (R Z7404 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,Z7585,(R u65 Z69 65)⟩,⟨Z767,Z4804,Z767,Z767⟩,⟨Z1763,Z6004,Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R Z6608 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z258,Z3982,Z258,Z258⟩,⟨Z1023,Z5005,Z1023,Z1023⟩,⟨(R u39 Z1996 39),Z6142,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2869 120),(R Z6827 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z376,Z4200,Z376,Z376⟩,⟨Z1192,Z5211,Z1192,Z1192⟩,⟨Z2203,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2203,Z2203⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z7188 u16 16) u80 80),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z561 u91 91),Z4533,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1489 93),Z5489,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6458 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3539,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,Z7734,(R u65 Z116 65)⟩,⟨Z921,Z4870,Z921,Z921⟩,⟨(R u100 Z1862 100),(R (R Z6041 u16 16) u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2591 49),(R Z6660 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,⟨(R u93 Z1082 93),Z5059,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6184,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z2946,(R (R Z6941 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z415 1),Z4258,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1218,Z5280,Z1218,Z1218⟩,⟨Z2236,(R (R Z6330 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3357,(R Z7221 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z590 u16 16),Z4671,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1556 29),Z5571,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),Z6494,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3574,(R (R Z7450 u16 16) u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7492,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4751,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5842,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),Z6544,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z173,Z3816,Z173,Z173⟩,⟨Z985,Z4923,Z985,Z985⟩,⟨Z1943,Z6082,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6752 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4104,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1140,Z5101,Z1140,Z1140⟩,⟨Z2152,Z6238,Z2152,Z2152⟩,⟨(R Z3051 u91 91),(R (R Z7069 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z496,Z4334,Z496,Z496⟩,⟨(R u27 (R Z1381 u25 25) 27),Z5366,(R u27 (R Z1381 u25 25) 27),(R u27 (R Z1381 u25 25) 27)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6384,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3455,(R Z7332 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R Z7533 u116 116),(R u1 Z41 1)⟩,⟨(R Z719 u80 80),Z4778,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1734 u36 36),Z5977,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2519 113),(R Z6578 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1002,Z4957,Z1002,Z1002⟩,⟨Z1971,Z6117,Z1971,Z1971⟩,⟨Z2787,Z6799,Z2787,Z2787⟩⟩,⟨⟨Z354,Z4168,Z354,Z354⟩,⟨Z1161,Z5178,Z1161,Z1161⟩,⟨Z2184,(R Z6272 u116 116),Z2184,Z2184⟩,⟨Z3211,(R Z7107 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u27 Z524 27),Z4418,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u124 Z1457 124),Z5425,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2313 109),Z6430,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3505,(R (R Z7409 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3725,(R Z7636 u88 88),Z88⟩,⟨(R Z774 u80 80),Z4812,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u100 Z1799 100),Z6012,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2556 113),Z6624,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3991,Z263,Z263⟩,⟨(R Z1039 u116 116),Z5022,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u39 Z2003 39),Z6150,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z6886 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z380,Z4219,Z380,Z380⟩,⟨(R Z1197 u88 88),Z5221,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2210,(R (R Z6310 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3320,(R (R Z7192 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨(R u93 Z1493 93),Z5502,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z6466 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3545,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z930 u90 90),Z4884,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6050,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z4052,Z290,Z290⟩,⟨Z1096,Z5067,Z1096,Z1096⟩,⟨(R u45 Z2089 45),Z6194,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z6954,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4278,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1299 93),Z5298,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,(R (R Z6340 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3375,(R Z7242 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z595,Z4691,Z595,Z595⟩,⟨(R u29 (R u27 Z1566 27) 29),Z5718,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u45 Z2398 45),Z6502,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3589,(R (R Z7459 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R (R Z7469 u16 16) u80 80),(R u1 Z6 1)⟩,⟨Z606,Z4708,Z606,Z606⟩,⟨(R u93 Z1582 93),Z5733,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z6518,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z936,Z4904,Z936,Z936⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6696,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z295,Z4066,Z295,Z295⟩,⟨Z1107,Z5077,Z1107,Z1107⟩,⟨(R u109 Z2116 109),Z6204,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z6984,Z2999,Z2999⟩⟩,⟨⟨(R u26 Z465 26),Z4294,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1327 26),Z5318,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨Z3395,(R (R Z7298 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R Z7501 u88 88),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4759,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5954,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6554,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3854,Z178,Z178⟩,⟨Z991,Z4932,Z991,Z991⟩,⟨(R Z1950 u46 46),Z6092,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2751 62),(R (R Z6780 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,⟨(R Z1145 u88 88),Z5114,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2161 u46 46),(R Z6248 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R Z7075 u16 16) u80 80),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨Z507,Z4352,Z507,Z507⟩,⟨Z1413,Z5384,Z1413,Z1413⟩,⟨(R u100 Z2283 100),(R Z6402 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3463,Z7370,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R Z7568 u88 88),(R u65 Z62 65)⟩,⟨Z741,Z4788,Z741,Z741⟩,⟨(R u100 Z1750 100),Z5986,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2525 49),Z6588,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1007,Z4968,Z1007,Z1007⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u120 Z2815 120),(R Z6812 u116 116),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z363,Z4187,Z363,Z363⟩,⟨Z1171,Z5197,Z1171,Z1171⟩,⟨Z2189,Z6288,Z2189,Z2189⟩,⟨(R Z3260 u128 128),Z7120,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z543,Z4526,Z543,Z543⟩,⟨(R u29 Z1480 29),Z5458,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2318 109),Z6440,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3527,(R (R Z7418 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R Z7653 u88 88),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4821,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1848 100),Z6022,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2576 49),Z6640,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z275,Z4008,Z275,Z275⟩,⟨(R u29 Z1050 29),Z5037,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2045,Z6162,Z2045,Z2045⟩,⟨(R u113 Z2921 113),Z6924,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4234,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1204,Z5234,Z1204,Z1204⟩,⟨Z2224,(R (R Z6318 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3333,(R (R Z7199 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z575,Z4603,Z575,Z575⟩,⟨(R u93 Z1528 93),Z5541,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2381 u126 126),(R Z6476 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3563,(R (R Z7437 u16 16) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R (R (R Z7476 u16 16) u80 80) u116 116),(R u1 Z11 1)⟩,⟨(R Z613 u80 80),Z4737,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1595 93),Z5746,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u64 Z2452 64),Z6533,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z158,Z3795,Z158,Z158⟩,⟨(R u27 Z954 27),Z4910,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),Z6735,(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z299,Z4080,Z299,Z299⟩,⟨(R Z1116 u30 30),Z5083,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2133,Z6216,Z2133,Z2133⟩,⟨(R u124 Z3026 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4310,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R u26 (R Z1332 u25 25) 26) u30 30),Z5326,(R (R u26 (R Z1332 u25 25) 26) u30 30),(R (R u26 (R Z1332 u25 25) 26) u30 30)⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6356 u88 88),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3432,(R (R Z7303 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R (R Z7506 u88 88) u116 116),(R u65 Z34 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4767,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5962,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6561,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3873,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z995,Z4941,Z995,Z995⟩,⟨Z1961,Z6104,Z1961,Z1961⟩,⟨(R u120 Z2764 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z347,Z4146,Z347,Z347⟩,⟨Z1149,Z5147,Z1149,Z1149⟩,⟨Z2176,Z6256,Z2176,Z2176⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R Z7080 u16 16) u80 80),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z511 u90 90),Z4378,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u27 Z1418 27),Z5398,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6412,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3488,(R (R Z7401 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z7575 u88 88),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z4798,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u100 Z1754 100),Z5994,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z249,Z3930,Z249,Z249⟩,⟨Z1014,Z4974,Z1014,Z1014⟩,⟨(R u39 Z1987 39),Z6136,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2822 120),(R (R Z6823 u88 88) u116 116),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z372,Z4195,Z372,Z372⟩,⟨Z1187,Z5203,Z1187,Z1187⟩,⟨Z2197,(R (R Z6300 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7175,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z556,Z4530,Z556,Z556⟩,⟨(R u93 Z1486 93),Z5475,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6452 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3534,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R (R Z7675 u88 88) u116 116),(R u1 Z103 1)⟩,⟨(R u26 Z894 26),Z4853,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u100 Z1855 100),Z6036,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2587 49),(R Z6654 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z4028,Z282,Z282⟩,⟨(R u93 Z1070 93),Z5050,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u120 Z2070 120),(R (R Z6174 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2934 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4252,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1212,Z5263,Z1212,Z1212⟩,⟨Z2232,(R (R Z6324 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩,⟨⟨Z585,Z4651,Z585,Z585⟩,⟨Z1553,Z5558,Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R Z6484 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3569,(R (R Z7444 u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7486 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4745,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5806,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6538,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z166 u36 36),Z3808,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z972,Z4920,Z972,Z972⟩,⟨Z1936,Z6076,Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R Z6742 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z308,Z4099,Z308,Z308⟩,⟨Z1128,Z5093,Z1128,Z1128⟩,⟨Z2145,Z6228,Z2145,Z2145⟩,⟨(R u124 Z3033 124),Z7061,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z486,Z4316,Z486,Z486⟩,⟨(R u27 Z1370 27),Z5335,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u124 Z2271 124),Z6374,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3451,(R Z7308 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R Z7510 u88 88),(R u1 Z38 1)⟩,⟨Z716,Z4773,Z716,Z716⟩,⟨Z1712,(R (R Z5972 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6572,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3877,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z999,Z4947,Z999,Z999⟩,⟨Z1967,(R (R Z6110 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u120 Z2776 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z351 u103 103),Z4163,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1155,Z5164,Z1155,Z1155⟩,⟨Z2180,Z6264,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7095 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z519,Z4402,Z519,Z519⟩,⟨(R u26 Z1425 26),Z5411,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 Z2308 45),Z6422,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3496,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R Z7612 u116 116),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),Z4806,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,(R Z6006 u116 116),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6614,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z260,Z3986,Z260,Z260⟩,⟨Z1029,Z5006,Z1029,Z1029⟩,⟨(R u39 Z1998 39),Z6144,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),Z6831,(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z377 u16 16),Z4210,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨Z2204,(R (R Z6306 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3317,(R (R Z7189 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z562 u91 91),Z4534,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1490 93),Z5493,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6460 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3540,(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7748 u116 116),(R u65 Z117 65)⟩,⟨Z922,Z4871,Z922,Z922⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z6042 u16 16) u80 80),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u113 Z2612 113),(R Z6664 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4047,Z287,Z287⟩,⟨(R u93 Z1083 93),Z5062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u120 Z2076 120),(R Z6186 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z2952 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4260,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1223 u56 56),Z5284,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2237,(R (R Z6332 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3359,(R Z7227 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u16 16),Z4672,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1557 29),Z5572,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3575,(R (R Z7451 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7494,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4752,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5846,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2497 49),(R Z6546 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3817,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z986 u91 91),Z4926,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1945 u46 46),Z6084,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2720 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z321,Z4119,Z321,Z321⟩,⟨Z1141,Z5104,Z1141,Z1141⟩,⟨Z2156,Z6241,Z2156,Z2156⟩,⟨(R u124 Z3081 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z498,Z4336,Z498,Z498⟩,⟨(R u27 (R Z1382 u25 25) 27),Z5367,(R u27 (R Z1382 u25 25) 27),(R u27 (R Z1382 u25 25) 27)⟩,⟨(R u100 Z2277 100),Z6386,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3456,(R Z7336 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R Z7546 u116 116),(R u1 Z42 1)⟩,⟨(R Z720 u80 80),Z4779,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1735 u36 36),Z5978,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2521 113),(R Z6580 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1003,Z4959,Z1003,Z1003⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨(R u39 Z2801 39),Z6803,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z356,Z4169,Z356,Z356⟩,⟨Z1165,Z5182,Z1165,Z1165⟩,⟨Z2185,Z6276,Z2185,Z2185⟩,⟨(R u64 Z3216 64),(R Z7108 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u27 Z528 27),Z4419,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u124 Z1458 124),Z5426,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R (R Z7637 u88 88) u116 116),(R u1 Z89 1)⟩,⟨Z776,Z4815,Z776,Z776⟩,⟨(R u100 Z1800 100),Z6014,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2557 113),(R Z6630 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z265,Z3992,Z265,Z265⟩,⟨(R (R Z1040 u88 88) u116 116),Z5023,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2030,Z6152,Z2030,Z2030⟩,⟨(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R Z6889 u88 88),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z383,Z4220,Z383,Z383⟩,⟨(R Z1198 u88 88),Z5224,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2211,(R (R Z6312 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3324,(R (R Z7194 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z567,Z4551,Z567,Z567⟩,⟨(R u93 Z1496 93),Z5533,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),(R Z6468 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3546,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z931 u90 90),Z4888,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6052,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z4055,Z291,Z291⟩,⟨Z1098,Z5068,Z1098,Z1098⟩,⟨(R u45 Z2090 45),Z6196,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z6960,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z455,Z4280,Z455,Z455⟩,⟨(R (R Z1304 u90 90) u91 91),Z5302,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2241,(R (R Z6341 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3378,Z7265,Z3378,Z3378⟩⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨(R u29 Z1567 29),Z5719,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6504,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R Z7471 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z607,Z4733,Z607,Z607⟩,⟨(R u93 Z1583 93),Z5737,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6520,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z141,Z3774,Z141,Z141⟩,⟨(R u27 Z941 27),Z4905,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u109 Z1906 109),Z6062,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z6716 u16 16) u80 80),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z296,Z4068,Z296,Z296⟩,⟨Z1108,Z5079,Z1108,Z1108⟩,⟨(R u109 Z2121 109),Z6208,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u27 Z3017 27),Z6994,(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨(R u26 Z471 26),Z4295,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R u26 (R Z1328 u25 25) 26) u30 30),Z5320,(R (R u26 (R Z1328 u25 25) 26) u30 30),(R (R u26 (R Z1328 u25 25) 26) u30 30)⟩,⟨Z2255,Z6352,Z2255,Z2255⟩,⟨Z3397,(R (R Z7299 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7502 u88 88),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4761,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5956,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z179,Z3861,Z179,Z179⟩,⟨Z992,Z4936,Z992,Z992⟩,⟨Z1956,Z6094,Z1956,Z1956⟩,⟨(R u62 Z2754 62),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨Z1146,Z5139,Z1146,Z1146⟩,⟨(R Z2162 u46 46),Z6249,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R (R Z7076 u16 16) u80 80) u116 116),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z508 u90 90),Z4366,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u27 (R u26 Z1414 26) 27),Z5385,(R u27 (R u26 Z1414 26) 27),(R u27 (R u26 Z1414 26) 27)⟩,⟨(R u124 Z2284 124),(R Z6404 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3464,(R (R Z7398 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7570 u88 88),(R u65 Z63 65)⟩,⟨Z742,Z4790,Z742,Z742⟩,⟨(R u100 Z1751 100),Z5988,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2526 49),Z6590,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1008,Z4970,Z1008,Z1008⟩,⟨(R u39 Z1978 39),Z6130,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2817 120),(R Z6818 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z365,Z4188,Z365,Z365⟩,⟨Z1172,Z5199,Z1172,Z1172⟩,⟨Z2191,(R (R Z6293 u16 16) u80 80),Z2191,Z2191⟩,⟨(R Z3261 u128 128),Z7145,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z545,Z4527,Z545,Z545⟩,⟨(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61),Z5459,(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u25 25) 29) u30 30) u61 61)⟩,⟨(R u109 Z2319 109),Z6442,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3530,(R (R Z7420 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R (R Z7654 u88 88) u116 116),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4825,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1849 100),Z6030,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2577 49),Z6644,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z4016,Z276,Z276⟩,⟨(R u29 Z1051 29),Z5041,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6164,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u113 Z2927 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4235,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1206,Z5259,Z1206,Z1206⟩,⟨Z2225,(R (R Z6320 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3335,(R (R Z7200 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z579,Z4604,Z579,Z579⟩,⟨(R u93 Z1529 93),Z5552,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R Z6478 u88 88),Z2382,Z2382⟩,⟨Z3564,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4740,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1604 u91 91),Z5797,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6534,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z162,Z3797,Z162,Z162⟩,⟨Z959,Z4912,Z959,Z959⟩,⟨Z1925,Z6070,Z1925,Z1925⟩,⟨(R u49 Z2682 49),(R Z6736 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R Z1117 u30 30),Z5087,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2136,Z6218,Z2136,Z2136⟩,⟨(R u124 Z3028 124),Z7055,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4311,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R u26 Z1333 26) u30 30),Z5329,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6362,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3433,(R (R Z7304 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3674,(R Z7507 u88 88),Z35⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4768,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6562,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3874,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z996,Z4943,Z996,Z996⟩,⟨Z1962,Z6105,Z1962,Z1962⟩,⟨Z2770,(R (R Z6786 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z348 u103 103),Z4147,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1151,Z5158,Z1151,Z1151⟩,⟨Z2177,Z6258,Z2177,Z2177⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z7083 u88 88),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨Z512,Z4379,Z512,Z512⟩,⟨(R u27 Z1419 27),Z5402,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2302 45),Z6414,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3489,(R (R Z7402 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7580,(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z4799,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,Z5996,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6604,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z251,Z3976,Z251,Z251⟩,⟨Z1017,Z4978,Z1017,Z1017⟩,⟨(R u39 Z1989 39),Z6138,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2831,(R Z6824 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z374 u16 16),Z4196,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1190,Z5207,Z1190,Z1190⟩,⟨Z2198,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2198,Z2198⟩,⟨(R u64 Z3274 64),(R Z7176 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4531,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1487 93),Z5476,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6454 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3536,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,Z7705,(R u1 Z104 1)⟩,⟨(R u26 Z897 26),Z4854,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u100 Z1857 100),Z6038,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2588 49),(R Z6656 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z284,Z4030,Z284,Z284⟩,⟨(R u93 Z1076 93),Z5057,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u120 Z2072 120),Z6178,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2939 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z406,Z4254,Z406,Z406⟩,⟨Z1213,Z5267,Z1213,Z1213⟩,⟨Z2233,(R (R (R Z6326 u16 16) u80 80) u116 116),Z2233,Z2233⟩,⟨Z3352,(R Z7215 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z586 u16 16),Z4655,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z5566,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u45 Z2386 45),(R Z6486 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3570,(R (R Z7445 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7489 u88 88),(R u65 Z22 65)⟩,⟨Z618,Z4746,Z618,Z618⟩,⟨(R (R Z1653 u80 80) u88 88),Z5810,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6540,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z167 u36 36),Z3811,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z983 u91 91),Z4921,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1937,(R Z6078 u116 116),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6748,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4102,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1138,Z5096,Z1138,Z1138⟩,⟨Z2150,(R (R Z6234 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3037,(R Z7062 u116 116),Z3037,Z3037⟩⟩,⟨⟨Z489,Z4326,Z489,Z489⟩,⟨(R u27 Z1377 27),Z5339,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2272,(R Z6378 u116 116),Z2272,Z2272⟩,⟨Z3452,(R Z7314 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7516 u116 116),(R u1 Z39 1)⟩,⟨Z717,Z4775,Z717,Z717⟩,⟨Z1730,Z5974,Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z6574,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3878,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1000,Z4951,Z1000,Z1000⟩,⟨Z1968,(R (R Z6112 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2779,(R (R Z6791 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z352 u103 103),Z4164,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1158,Z5173,Z1158,Z1158⟩,⟨Z2182,Z6268,Z2182,Z2182⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7096,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u27 Z520 27),Z4403,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u26 Z1427 26),Z5420,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 Z2310 45),(R Z6426 u116 116),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3498,(R (R Z7406 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R Z7633 u88 88),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),Z4807,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u39 Z1783 39),(R Z6008 u116 116),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z3988,Z261,Z261⟩,⟨(R (R Z1037 u88 88) u116 116),Z5007,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u39 Z1999 39),(R Z6146 u116 116),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),Z6856,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z378 u16 16),Z4211,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1195 u88 88),Z5216,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2206,(R (R Z6308 u16 16) u80 80),Z2206,Z2206⟩,⟨Z3318,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z563 u91 91),Z4535,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1491 93),Z5494,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6462 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3542,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z925,Z4875,Z925,Z925⟩,⟨(R (R u100 Z1867 100) u116 116),Z6046,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u113 Z2613 113),(R Z6666 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,Z4048,Z288,Z288⟩,⟨Z1091,Z5064,Z1091,Z1091⟩,⟨Z2083,(R Z6188 u88 88),Z2083,Z2083⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z6947 u88 88),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4270,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1224 u56 56),Z5293,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2238,(R (R Z6334 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3366,(R Z7231 u88 88),Z3366,Z3366⟩⟩,⟨⟨Z593,Z4675,Z593,Z593⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5576,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6498,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3577,(R (R Z7454 u16 16) u80 80),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7495 u116 116),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4753,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5856,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R Z6548 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨(R Z988 u91 91),Z4928,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1946 u46 46),Z6086,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2731,(R Z6767 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,⟨(R Z1142 u88 88),Z5106,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2157 u46 46),Z6242,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3082 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z500,Z4349,Z500,Z500⟩,⟨(R u27 (R Z1383 u25 25) 27),Z5368,(R u27 (R Z1383 u25 25) 27),(R u27 (R Z1383 u25 25) 27)⟩,⟨(R u124 Z2278 124),Z6390,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3458,(R (R Z7337 u88 88) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R Z7553 u116 116),(R u1 Z43 1)⟩,⟨(R Z721 u80 80),Z4783,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1736 u36 36),Z5980,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2522,Z6582,Z2522,Z2522⟩⟩,⟨⟨Z218,Z3882,Z218,Z218⟩,⟨Z1004,Z4960,Z1004,Z1004⟩,⟨Z1973,Z6120,Z1973,Z1973⟩,⟨(R u39 Z2804 39),(R Z6806 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z357,Z4170,Z357,Z357⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨Z2186,Z6278,Z2186,Z2186⟩,⟨(R Z3237 u61 61),(R Z7109 u88 88),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u27 Z531 27),Z4420,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u124 Z1459 124),Z5430,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3508,(R (R Z7412 u16 16) u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3727,(R Z7643 u88 88),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4817,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z6016,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6632 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3994,Z267,Z267⟩,⟨(R (R Z1041 u88 88) u116 116),Z5024,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u39 Z2032 39),Z6154,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R Z6902 u16 16) u80 80),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z386,Z4227,Z386,Z386⟩,⟨(R Z1199 u88 88),Z5228,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2212,(R (R Z6313 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3325,(R (R Z7195 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z569,Z4552,Z569,Z569⟩,⟨(R u93 Z1497 93),Z5535,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R Z6470 u88 88) u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3547,(R (R Z7434 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,Z4889,Z932,Z932⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6054 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4058,Z292,Z292⟩,⟨Z1099,Z5072,Z1099,Z1099⟩,⟨(R u45 Z2095 45),Z6198,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2975 124),(R Z6971 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z459,Z4286,Z459,Z459⟩,⟨(R u26 Z1321 26),Z5306,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2242,(R (R Z6342 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3382,(R (R Z7293 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z600,Z4705,Z600,Z600⟩,⟨(R u29 Z1568 29),Z5720,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6508,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3593,(R (R Z7463 u16 16) u80 80),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z7472 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z611,Z4734,Z611,Z611⟩,⟨(R u93 Z1593 93),Z5738,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z6524,Z2435,Z2435⟩⟩,⟨⟨Z146,Z3793,Z146,Z146⟩,⟨(R u27 Z944 27),Z4906,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u109 Z1917 109),Z6064,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2652 u36 36) u60 60),Z6720,(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z297,Z4078,Z297,Z297⟩,⟨Z1111,Z5081,Z1111,Z1111⟩,⟨(R u109 Z2122 109),(R Z6210 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u27 Z3018 27),(R (R Z7038 u16 16) u80 80),(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨Z472,Z4296,Z472,Z472⟩,⟨(R (R u26 (R Z1329 u25 25) 26) u30 30),Z5321,(R (R u26 (R Z1329 u25 25) 26) u30 30),(R (R u26 (R Z1329 u25 25) 26) u30 30)⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6353 u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3399,(R (R Z7300 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7503 u88 88),(R u65 Z31 65)⟩,⟨Z671,Z4762,Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5958,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6558,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3866,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z993,Z4937,Z993,Z993⟩,⟨Z1957,Z6096,Z1957,Z1957⟩,⟨(R Z2757 u56 56),(R (R Z6782 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z340,Z4132,Z340,Z340⟩,⟨(R Z1147 u88 88),Z5142,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z6252,Z2170,Z2170⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7077 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z509 u90 90),Z4367,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u27 (R u26 Z1415 26) 27),Z5389,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6408,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3465,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,(R Z7571 u88 88),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),Z4793,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u100 Z1752 100),Z5990,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2527 49),Z6592,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3889,Z244,Z244⟩,⟨Z1009,Z4972,Z1009,Z1009⟩,⟨(R u39 Z1983 39),Z6132,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2818 120),(R Z6821 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z366,Z4192,Z366,Z366⟩,⟨Z1173,Z5201,Z1173,Z1173⟩,⟨Z2192,(R (R Z6294 u16 16) u80 80),Z2192,Z2192⟩,⟨Z3263,(R Z7152 u116 116),Z3263,Z3263⟩⟩,⟨⟨Z547,Z4528,Z547,Z547⟩,⟨(R u93 Z1484 93),Z5463,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3531,(R (R Z7421 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,(R (R Z7661 u88 88) u116 116),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4850,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1851 100),Z6032,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2578 49),Z6645,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,Z4023,Z277,Z277⟩,⟨(R u29 Z1056 29),Z5042,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6170,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4236,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1207,Z5261,Z1207,Z1207⟩,⟨Z2230,(R (R Z6321 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩,⟨⟨Z580,Z4619,Z580,Z580⟩,⟨(R u93 Z1534 93),Z5553,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6480 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3566,(R (R Z7439 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R (R Z7481 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z615,Z4742,Z615,Z615⟩,⟨Z1606,Z5801,Z1606,Z1606⟩,⟨(R Z2483 u80 80),Z6536,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z164 u36 36),Z3799,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z968,Z4915,Z968,Z968⟩,⟨Z1930,Z6072,Z1930,Z1930⟩,⟨(R u49 Z2694 49),Z6737,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z302,Z4095,Z302,Z302⟩,⟨(R Z1119 u30 30),Z5088,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2138,Z6220,Z2138,Z2138⟩,⟨(R u124 Z3030 124),(R Z7056 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4312,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u27 Z1368 27),Z5331,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2269,Z6366,Z2269,Z2269⟩,⟨Z3434,(R (R Z7305 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R Z7508 u88 88),(R u1 Z36 1)⟩,⟨Z714,Z4769,Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6564,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z997,Z4945,Z997,Z997⟩,⟨Z1963,Z6106,Z1963,Z1963⟩,⟨(R u120 Z2772 120),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4148,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1152,Z5159,Z1152,Z1152⟩,⟨Z2178,Z6260,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7084,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u27 Z515 27),Z4380,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1421 27),Z5403,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2305 45),Z6416,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3491,(R (R Z7403 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R Z7582 u116 116),(R u65 Z68 65)⟩,⟨Z750,Z4802,Z750,Z750⟩,⟨Z1756,Z6000,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6606 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z256,Z3980,Z256,Z256⟩,⟨Z1018,Z5003,Z1018,Z1018⟩,⟨(R u39 Z1994 39),Z6140,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2839 u103 103),(R Z6826 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z375 u16 16),Z4198,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1191,Z5208,Z1191,Z1191⟩,⟨Z2199,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2199,Z2199⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7185,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z560,Z4532,Z560,Z560⟩,⟨(R u93 Z1488 93),Z5480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z6456 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3538,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7706 u116 116),(R u65 Z115 65)⟩,⟨Z906,Z4858,Z906,Z906⟩,⟨(R u100 Z1859 100),Z6040,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2589 49),(R Z6658 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z4031,Z285,Z285⟩,⟨(R u93 Z1077 93),Z5058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6182,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨Z2942,(R (R Z6939 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1215,Z5279,Z1215,Z1215⟩,⟨Z2235,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2235,Z2235⟩,⟨Z3353,Z7216,Z3353,Z3353⟩⟩,⟨⟨(R Z588 u16 16),Z4656,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1555 29),Z5567,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6488 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3572,(R (R Z7446 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7490,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4750,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5838,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6541,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z172,Z3813,Z172,Z172⟩,⟨(R Z984 u91 91),Z4922,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1940,(R Z6080 u116 116),Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4103,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1139,Z5097,Z1139,Z1139⟩,⟨Z2151,(R (R Z6236 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3042,(R (R Z7068 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z492,Z4327,Z492,Z492⟩,⟨(R u27 Z1380 27),Z5364,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R u124 Z2274 124),Z6382,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3454,(R Z7320 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7518,(R u1 Z40 1)⟩,⟨(R Z718 u80 80),Z4777,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1733 u36 36),Z5976,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2518 113),Z6576,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z188,Z3879,Z188,Z188⟩,⟨Z1001,Z4955,Z1001,Z1001⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R Z2785 u126 126),(R Z6794 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,⟨Z1160,Z5177,Z1160,Z1160⟩,⟨Z2183,(R Z6270 u116 116),Z2183,Z2183⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z7101 u116 116),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R u27 Z522 27),Z4404,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1456,Z5422,Z1456,Z1456⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6428 u116 116),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3500,(R (R Z7408 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3724,(R Z7635 u88 88),Z87⟩,⟨(R Z773 u80 80),Z4808,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1789 u36 36),Z6010,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2555 113),Z6620,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z3990,Z262,Z262⟩,⟨(R (R Z1038 u88 88) u116 116),Z5011,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u39 Z2001 39),(R Z6148 u116 116),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z6863 u116 116),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4212,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1196 u88 88),Z5217,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,(R (R Z6309 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3319,(R (R Z7191 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z564 u91 91),Z4536,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1492 93),Z5498,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R Z6464 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3543,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z928,Z4883,Z928,Z928⟩,⟨(R (R u100 Z1868 100) u116 116),Z6048,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u113 Z2614 113),(R Z6668 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z4051,Z289,Z289⟩,⟨Z1095,Z5066,Z1095,Z1095⟩,⟨(R u45 Z2084 45),Z6192,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2963 62),Z6952,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4272,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1225 u56 56),Z5297,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2239,(R (R Z6336 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3373,(R Z7235 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z594,Z4689,Z594,Z594⟩,⟨(R u29 (R u27 Z1565 27) 29),Z5580,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6500,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3578,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7497,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4754,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5886,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2506 113),Z6550,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3830,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z989,Z4930,Z989,Z989⟩,⟨(R Z1948 u46 46),Z6088,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2734,Z6771,Z2734,Z2734⟩⟩,⟨⟨Z329,Z4123,Z329,Z329⟩,⟨(R Z1143 u88 88),Z5109,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2158 u46 46),Z6244,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3088 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z503,Z4350,Z503,Z503⟩,⟨(R u27 (R Z1384 u25 25) 27),Z5372,(R u27 (R Z1384 u25 25) 27),(R u27 (R Z1384 u25 25) 27)⟩,⟨(R u124 Z2280 124),Z6394,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3460,Z7344,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z7562,(R u1 Z44 1)⟩,⟨Z722,Z4784,Z722,Z722⟩,⟨Z1737,(R Z5982 u88 88),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6584,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1005,Z4961,Z1005,Z1005⟩,⟨Z1974,(R Z6122 u88 88),Z1974,Z1974⟩,⟨(R u39 Z2806 39),Z6810,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z359,Z4171,Z359,Z359⟩,⟨Z1169,Z5193,Z1169,Z1169⟩,⟨Z2187,Z6280,Z2187,Z2187⟩,⟨(R Z3258 u128 128),(R Z7111 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z539,Z4519,Z539,Z539⟩,⟨(R (R Z1460 u90 90) u91 91),Z5455,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3509,(R (R Z7415 u16 16) u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R Z7645 u88 88),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4819,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1845 100),Z6018,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2574 u116 116),Z6636,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z268,Z4006,Z268,Z268⟩,⟨Z1042,Z5028,Z1042,Z1042⟩,⟨(R u39 Z2034 39),Z6156,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2895 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z392,Z4231,Z392,Z392⟩,⟨Z1202,Z5229,Z1202,Z1202⟩,⟨Z2215,(R (R Z6314 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3327,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z573,Z4595,Z573,Z573⟩,⟨(R u93 Z1498 93),Z5536,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R (R Z6472 u88 88) u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3550,(R (R Z7435 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z933 u90 90),Z4893,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1879 45),(R Z6056 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2626 u116 116),Z6692,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z293,Z4060,Z293,Z293⟩,⟨Z1102,Z5073,Z1102,Z1102⟩,⟨(R u109 Z2110 109),Z6200,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R Z6973 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z460,Z4290,Z460,Z460⟩,⟨(R u26 Z1322 26),Z5313,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2243,(R (R Z6344 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3392,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z601,Z4706,Z601,Z601⟩,⟨(R u29 Z1569 29),Z5724,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),(R Z6512 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3594,(R (R Z7466 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40648 ok40648)
