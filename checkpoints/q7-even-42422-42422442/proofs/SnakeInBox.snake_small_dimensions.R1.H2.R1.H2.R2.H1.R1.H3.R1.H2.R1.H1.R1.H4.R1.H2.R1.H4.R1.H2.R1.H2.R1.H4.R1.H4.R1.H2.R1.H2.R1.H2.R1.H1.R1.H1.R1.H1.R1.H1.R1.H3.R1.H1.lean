import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371810767442782191646) (lf 57349) (lf 57349)) (node (lf 10847144907794660253702) (lf 129755526299716) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 48933972254741) (lf 1144050111280365750)) (node (node (lf 92919001391241) (lf 8855401020266358947884) (lf 92919001391241) (lf 92919001391241)) (lf 1062952877763625100) (lf 1008925627771322520) (lf 3391803)) (node (node (lf 9731948684) (lf 8855392024062220468288) (lf 9731948684) (lf 9731948684)) (lf 65424633258007) (lf 1876069) (lf 8855211853688846254096)) (node (node (lf 7896026202252887867526) (lf 140746884644876) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1581121) (lf 131957302050988) (lf 86871887822876))) (node (node (node (lf 2483134469) (lf 7895981175048344272936) (lf 2483134469) (lf 2483134469)) (lf 2751782949) (lf 121510330671253) (lf 70927023743041)) (node (node (lf 909820592747806859) (lf 9371765740242601426990) (lf 909820592747806859) (lf 909820592747806859)) (lf 4362461229) (lf 761941) (lf 3408225)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 4362526745) (lf 15369543845) (lf 7896071233846752313360)) (node (node (lf 119307280490633) (lf 118757188632596) (lf 119307280490633) (lf 119307280490633)) (lf 125358554259588) (lf 140203773452463) (lf 95667980976156))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 128104447402121) (lf 14564384919) (lf 3178761)) (node (node (lf 774704907479523466) (lf 100067638165556) (lf 774704907479523466) (lf 774704907479523466)) (lf 7583834129) (lf 17114603743) (lf 3416479)) (node (node (lf 117110136348821) (lf 82472499068936) (lf 117110136348821) (lf 117110136348821)) (lf 1548349) (lf 2023655) (lf 9371648634557661675544)) (node (node (lf 120958896808076) (lf 127554489745446) (lf 120958896808076) (lf 120958896808076)) (lf 15638143177) (lf 132507124990184) (lf 131951865233436))) (node (node (node (lf 40134926082057) (lf 7822239236948668891180) (lf 40134926082057) (lf 40134926082057)) (lf 15771984011) (lf 12691792317210438565912) (lf 3490079)) (node (node (lf 10671480971) (lf 105565330604086) (lf 10671480971) (lf 10671480971)) (lf 7852171301) (lf 141302345474265) (lf 6346391609265000529936)) (node (node (lf 118207768879251) (lf 140746616209416) (lf 118207768879251) (lf 118207768879251)) (lf 4228309023) (lf 1049465172316979368) (lf 7822284261949826400280)) (node (node (lf 10773348927599370608644) (lf 130856380121176) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1663119) (lf 134705544077493) (lf 94568603549726)))) (node (node (node (node (lf 1138821) (lf 8855401012569777553438) (lf 1138821) (lf 1138821)) (node (lf 127005338443943) (lf 129756868477016) (lf 127005338443943) (lf 127005338443943)) (lf 102762974726248130400632852) (lf 2089087)) (node (node (lf 6198790635083801870468) (lf 1409068) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468943) (lf 1558297154291384394) (lf 3260741)) (node (node (lf 10134659219) (lf 8265105220901695832128) (lf 10134659219) (lf 10134659219)) (lf 135802505322663) (lf 7852564549) (lf 7084333429808762830864)) (node (node (lf 13745439023113) (lf 118756785979406) (lf 13745439023113) (lf 13745439023113)) (lf 140750441922748) (lf 69826572574767) (lf 92369446043676))) (node (node (node (lf 9463472261) (lf 95668786282536) (lf 9463472261) (lf 9463472261)) (lf 2751782921) (lf 9003002018649834406036) (lf 141304358904001)) (node (node (lf 3020038157) (lf 105564793733166) (lf 3020038157) (lf 3020038157)) (lf 3154452497) (lf 15101304989) (lf 3539297)) (node (node (lf 117108257235091) (lf 1753174) (lf 117108257235091) (lf 117108257235091)) (lf 3557105689) (lf 7986815079) (lf 9371810759746200797200)) (node (node (lf 972861642219094152) (lf 1228822) (lf 972861642219094152) (lf 972861642219094152)) (lf 14430052487) (lf 1974385) (lf 9371756723147742019612))) (node (node (node (lf 9597689991) (lf 139649252048936) (lf 9597689991) (lf 9597689991)) (lf 1044928033423917192) (lf 9076798002144061571222) (lf 3326223)) (node (node (lf 25840603766799) (lf 116560312827956) (lf 25840603766799) (lf 25840603766799)) (lf 3691421747) (lf 14967038111) (lf 3506559)) (node (node (lf 7822230220957885309074) (lf 1114120) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094009373) (lf 13282160193960349040680) (lf 7084306412609045069848)) (node (node (lf 1288081174635470870) (lf 118760409858116) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 128106595131529) (lf 1990771) (lf 6420223629252828135454))) (node (node (node (lf 79791760605869320014209028) (lf 9371765739143089799212) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 7315234853) (lf 119311441764505) (lf 3227941)) (node (node (lf 11745222791) (lf 8855401025763917086774) (lf 11745222791) (lf 11745222791)) (lf 134702859460757) (lf 140752589668572) (lf 86871082516496)) (node (node (lf 100615582834823) (lf 1146892) (lf 100615582834823) (lf 100615582834823)) (lf 8523341855) (lf 16040960235) (lf 105563317338136)) (node (node (lf 99517145063557) (lf 140753058660456) (lf 99517145063557) (lf 99517145063557)) (lf 16040845455) (lf 1103514964915290292) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 131951999451166) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 130857453863016) (lf 127005875364007) (lf 127005875364007)) (lf 134704470319301) (lf 141304358953199)) (node (node (lf 7379454317793767399558) (lf 98967723868206) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 131403384971407) (lf 1827027) (lf 3359063)) (node (node (lf 14161207443) (lf 131954281152576) (lf 14161207443) (lf 14161207443)) (lf 1107989974220161174) (lf 16443580645) (lf 9371729694952907980816)) (node (node (lf 48929945346057) (lf 130851414065166) (lf 48929945346057) (lf 48929945346057)) (lf 5704851525) (lf 132507192090799) (lf 6715389547731715719196))) (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (lf 2751766537) (lf 1761367) (lf 141304291786944)) (node (node (lf 95118293049483) (lf 116559910174766) (lf 95118293049483) (lf 95118293049483)) (lf 4362444841) (lf 6510338135) (lf 3342703)) (node (node (lf 86321931657349) (lf 1966192) (lf 86321931657349) (lf 86321931657349)) (lf 1414164371881738282) (lf 7986798631) (lf 116557896908816)) (node (node (lf 1279072873654419468) (lf 129752439291926) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1646665) (lf 7584194665) (lf 7896071240443822080028))) (node (node (node (lf 10134610055) (lf 95669054717996) (lf 10134610055) (lf 10134610055)) (lf 3154485291) (lf 48934106603545) (lf 3326231)) (node (node (lf 9731956875) (lf 131953475846196) (lf 9731956875) (lf 9731956875)) (lf 12148170899) (lf 1843297) (lf 7084234350616960499728)) (node (node (lf 1237015) (lf 7969741112153366380552) (lf 1237015) (lf 1237015)) (lf 12685058221) (lf 132506789404841) (lf 94568200896536)) (node (node (lf 122056462221454) (lf 1900648) (lf 122056462221454) (lf 122056462221454)) (lf 1925323) (lf 16577880275) (lf 92369580261406))) (node (node (node (lf 92919001325703) (lf 105564659515436) (lf 92919001325703) (lf 92919001325703)) (lf 130304812884133) (lf 123709622493385) (lf 3260711)) (node (node (lf 9346855575561) (lf 1490998) (lf 9346855575561) (lf 9346855575561)) (lf 1098981675319574676) (lf 942181) (lf 6715371526736136437776)) (node (node (lf 118208171532435) (lf 134149814779916) (lf 118208171532435) (lf 118208171532435)) (lf 17114341567) (lf 15772246187) (lf 9371909843336049639448)) (node (node (lf 125906229436549) (lf 8707908128071660404772) (lf 125906229436549) (lf 125906229436549)) (lf 16309199059) (lf 13798700558169410289718) (lf 98966650126366)))) (node (node (node (node (lf 1409359877) (lf 139648580960286) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981128999046) (lf 140753327095916) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 134704738771141) (lf 1153061708313116862)) (node (node (lf 11476770955) (lf 7822239238048180518958) (lf 11476770955) (lf 11476770955)) (lf 1071952929991475342) (lf 1810525) (lf 3277145)) (node (node (lf 29139004497941) (lf 116561655005256) (lf 29139004497941) (lf 29139004497941)) (lf 4362526773) (lf 15906676933) (lf 98965710602256)) (node (node (lf 5972893717) (lf 1212436) (lf 5972893717) (lf 5972893717)) (lf 125358554284229) (lf 140203907735727) (lf 9371720694350722990108))) (node (node (node (lf 13221666949) (lf 7896107275837910876200) (lf 13221666949) (lf 13221666949)) (lf 7046766601) (lf 14564384979) (lf 3162371)) (node (node (lf 95118293049477) (lf 131953073193006) (lf 95118293049477) (lf 95118293049477)) (lf 7583670289) (lf 6376054815) (lf 3252619)) (node (node (lf 117108257235077) (lf 76974940848136) (lf 117108257235077) (lf 117108257235077)) (lf 1564851) (lf 15638257831) (lf 131951059927056)) (node (node (lf 103914386137229) (lf 127554355527716) (lf 103914386137229) (lf 103914386137229)) (lf 57730333745161) (lf 141303419363565) (lf 116558702215196))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (lf 11611234443) (lf 53332287332425) (lf 3490077)) (node (node (lf 96217938927759) (lf 139650057355316) (lf 96217938927759) (lf 96217938927759)) (lf 16308920467) (lf 1585337444088922204) (lf 6346382602065745772560)) (node (node (lf 47832447049751) (lf 127552476479496) (lf 47832447049751) (lf 47832447049751)) (lf 1564735) (lf 128108474212521) (lf 95667712540696)) (node (node (lf 29140078370853) (lf 2015350) (lf 29140078370853) (lf 29140078370853)) (lf 7315431437) (lf 1675403390463148084) (lf 6715389548831227346974))) (node (node (node (lf 110510650499205) (lf 7896161321232462676012) (lf 110510650499205) (lf 110510650499205)) (lf 1062952877763674276) (lf 1008925627905638600) (lf 3244337)) (node (node (lf 79724190736521) (lf 109964048269376) (lf 79724190736521) (lf 79724190736521)) (lf 1499191) (lf 1925351) (lf 6420241635954756255760)) (node (node (lf 118209782210711) (lf 118756651761676) (lf 118209782210711) (lf 118209782210711)) (lf 12819226783) (lf 132507057873069) (lf 6346391615862070296604)) (node (node (lf 1026919682362613892) (lf 140748629475366) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16309182611) (lf 140204310323415) (lf 7896071241543333707806))))) (node (node (node (node (node (lf 155655) (lf 109961766567966) (lf 155655) (lf 155655)) (node (lf 10847144912192706764806) (lf 134153572876356) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 64327403610133) (lf 1144050111280234678)) (node (node (lf 110511187435657) (lf 117659287601196) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 778333) (lf 3506491)) (node (node (lf 9731948680) (lf 116561118134336) (lf 9731948680) (lf 9731948680)) (lf 65424633159703) (lf 7047258181) (lf 94567664025616)) (node (node (lf 7896026205551489900678) (lf 9003074034455920082956) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1056833) (lf 130307833233580) (lf 6346436651858344083484))) (node (node (node (lf 2483200005) (lf 94569274638376) (lf 2483200005) (lf 2483200005)) (lf 335911) (lf 134704470204565) (lf 70927023611969)) (node (node (lf 1155085) (lf 7822284274044454305838) (lf 1155085) (lf 1155085)) (lf 3154485265) (lf 6241820701) (lf 3440993)) (node (node (lf 83418980840614172431630340) (lf 1736788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 3691323417) (lf 9003074085041038983332) (lf 8855301925681393827856)) (node (node (lf 84122707067016) (lf 134150351650836) (lf 84122707067016) (lf 84122707067016)) (lf 1761481) (lf 16040911023) (lf 8855247889082935050268))) (node (node (node (lf 1543626759) (lf 131952670539816) (lf 1543626759) (lf 1543626759)) (lf 128104447385737) (lf 135804250415255) (lf 3211529)) (node (node (lf 774704907278172292) (lf 7896071253637961613364) (lf 774704907278172292) (lf 774704907278172292)) (lf 11215908652483279650832) (lf 15101321375) (lf 3359103)) (node (node (lf 117110136283269) (lf 82472499068936) (lf 117110136283269) (lf 117110136283269)) (lf 4362575901) (lf 16577781927) (lf 86871619387416)) (node (node (lf 990895282651824268) (lf 130853024677926) (lf 990895282651824268) (lf 990895282651824268)) (lf 14564270217) (lf 140753663541484) (lf 1277980))) (node (node (node (lf 79790579942186610048679940) (lf 7896026213243641315372) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1053937981860438154) (lf 12691760790363645214744) (lf 3522847)) (node (node (lf 11745222795) (lf 9371810780636921724982) (lf 11745222795) (lf 11745222795)) (lf 7852171285) (lf 1153045214564942040) (lf 6420178585559972954128)) (node (node (lf 87421443301511) (lf 8560262102494514708488) (lf 87421443301511) (lf 87421443301511)) (lf 8523341879) (lf 1080992019110232232) (lf 7896071238244798824472)) (node (node (lf 99517413531813) (lf 134154915053656) (lf 99517413531813) (lf 99517413531813)) (lf 16040681615) (lf 134706416615636) (lf 9371720695450234617886)))) (node (node (node (node (lf 1204357) (lf 117658348077086) (lf 1204357) (lf 1204357)) (node (lf 100616656707719) (lf 134154915053656) (lf 100616656707719) (lf 100616656707719)) (lf 119311307530437) (lf 14093889002893308837950)) (node (node (lf 7379382255801213173892) (lf 139649520484396) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 61026049777679) (lf 1827037) (lf 3391821)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 135801968320663) (lf 7852564517) (lf 8855220860888101011472)) (node (node (lf 1677910037) (lf 130851414065166) (lf 1677910037) (lf 1677910037)) (lf 140750441922748) (lf 13503521126143666995246) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 95668786282536) (lf 10000343173) (lf 10000343173)) (lf 7046766631) (lf 9002984002601856041108) (lf 141304358772929)) (node (node (lf 3020136461) (lf 8855337970971087274030) (lf 3020136461) (lf 3020136461)) (lf 4362461201) (lf 14832803997) (lf 3178857)) (node (node (lf 99516339626131) (lf 139652339056726) (lf 99516339626131) (lf 99516339626131)) (lf 4362412057) (lf 7047274535) (lf 109960827043856)) (node (node (lf 118757524684936) (lf 118757322850326) (lf 118757524684936) (lf 118757524684936)) (lf 1892567) (lf 62129856946281) (lf 7084369465202851627036))) (node (node (node (lf 10134560903) (lf 7084333445201925619756) (lf 10134560903) (lf 10134560903)) (lf 1044928033423917192) (lf 1777753) (lf 3178773)) (node (node (lf 9961448974183116652550) (lf 116560312827956) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 3557187603) (lf 2089183) (lf 6198790635077291409424)) (node (node (lf 7822230218758660702340) (lf 118756383326216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953559221) (lf 108807456308923179341512744) (lf 92369177608216)) (node (node (lf 1288081174635470862) (lf 134153572876356) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 128107668906121) (lf 7986913395) (lf 7084306415907579953182))) (node (node (node (lf 84122371432583) (lf 7822284272944942678060) (lf 84122371432583) (lf 84122371432583)) (lf 95119232770189) (lf 123709622509769) (lf 3260709)) (node (node (lf 11745353871) (lf 117659958689846) (lf 11745353871) (lf 11745353871)) (lf 134702322458773) (lf 140752589668568) (lf 6346436645261274316816)) (node (node (lf 118207768879239) (lf 118756651761676) (lf 118207768879239) (lf 118207768879239)) (lf 12953575607) (lf 15906726091) (lf 109961363914776)) (node (node (lf 125906229469349) (lf 135255768875116) (lf 125906229469349) (lf 125906229469349)) (lf 130856783528078) (lf 134705476960436) (lf 95668115193886)))) (node (node (node (node (lf 80273610948740) (lf 131951999451166) (lf 80273610948740) (lf 80273610948740)) (node (lf 819750800968704134) (lf 135255500439656) (lf 819750800968704134) (lf 819750800968704134)) (lf 117112149942421) (lf 141304358953151)) (node (node (lf 7379454317793767399556) (lf 98967723868206) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 131403384938639) (lf 1827019) (lf 3424599)) (node (node (lf 945853788350218387) (lf 1572928) (lf 945853788350218387) (lf 945853788350218387)) (lf 1107986125593821334) (lf 15638241477) (lf 6715425569931664982032)) (node (node (lf 5972893719) (lf 140747018862606) (lf 5972893719) (lf 5972893719)) (lf 11953940565910847266820) (lf 16175194343) (lf 8855211860285916020764))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 7046766629) (lf 12618104422856315822162) (lf 141304291655872)) (node (node (lf 86321394720901) (lf 8855401021365870575662) (lf 86321394720901) (lf 86321394720901)) (lf 3020234769) (lf 8523620447) (lf 3482023)) (node (node (lf 99516339658901) (lf 139654083887216) (lf 99516339658901) (lf 99516339658901)) (lf 1564861) (lf 16040927463) (lf 117657408552976)) (node (node (lf 1279072875734867988) (lf 91270471270436) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 57730333745221) (lf 8657969261) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 6715425585324827770924) (lf 11208351879) (lf 11208351879)) (lf 3020251147) (lf 53332287348809) (lf 3375389)) (node (node (lf 87420906365063) (lf 131953475846196) (lf 87420906365063) (lf 87420906365063)) (lf 16308936883) (lf 12987084341976450695256) (lf 83572547584016)) (node (node (lf 30238650343447) (lf 9445480638052814864392) (lf 30238650343447) (lf 30238650343447)) (lf 12685058205) (lf 128108608430249) (lf 7084333434206809341976)) (node (node (lf 122058542669974) (lf 1933420) (lf 122058542669974) (lf 122058542669974)) (lf 1663115) (lf 16577880243) (lf 9371702681051725103134))) (node (node (node (lf 110511187370119) (lf 8855337969871575646252) (lf 110511187370119) (lf 110511187370119)) (lf 130303739076749) (lf 123709622493337) (lf 3326247)) (node (node (lf 1140973581) (lf 139650191573046) (lf 1140973581) (lf 1140973581)) (lf 1098977826827436180) (lf 1892581) (lf 7084306408210998558736)) (node (node (lf 118209782145171) (lf 140746884644876) (lf 118209782145171) (lf 118209782145171)) (lf 12819292335) (lf 1071986469458493610) (lf 1245208)) (node (node (lf 810742502202318980) (lf 118758396592166) (lf 810742502202318980) (lf 810742502202318980)) (lf 14295916691) (lf 140204310421719) (lf 7084369466302363254814)))) (node (node (node (node (lf 2483101701) (lf 6420241649148895789096) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 134156391448686) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 119311307415701) (lf 1148553160883421374)) (node (node (lf 13624254603) (lf 7896026214343152943150) (lf 13624254603) (lf 13624254603)) (lf 1071961176664260750) (lf 6510321749) (lf 3359067)) (node (node (lf 46731190542357) (lf 1638472) (lf 46731190542357) (lf 46731190542357)) (lf 3691421737) (lf 15906676901) (lf 7084369458605781860368)) (node (node (lf 5972893705) (lf 118757188632596) (lf 5972893705) (lf 5972893705)) (lf 116561655931012) (lf 16175194287) (lf 6715398554930970476572))) (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 7046766601) (lf 119311441748119) (lf 3227907)) (node (node (lf 6346382602072256233604) (lf 1425454) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4362412049) (lf 8523603999) (lf 3342711)) (node (node (lf 117110136316053) (lf 6124958618387998687240) (lf 117110136316053) (lf 117110136316053)) (lf 1564843) (lf 16577847527) (lf 1179664)) (node (node (lf 103364630315148) (lf 140748495257636) (lf 103364630315148) (lf 103364630315148)) (lf 14564270277) (lf 141303419363561) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (lf 15772000427) (lf 53332287332377) (lf 3359007)) (node (node (lf 10671497359) (lf 7822284278442500816950) (lf 10671497359) (lf 10671497359)) (lf 1089971177462849682) (lf 1585337444088922200) (lf 85771570872336)) (node (node (lf 84023517546404981246148614) (lf 129751499767816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4362592303) (lf 132506789159081) (lf 98966247473176)) (node (node (lf 10773348927599370633253) (lf 2097280) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 1495254456089526284) (lf 13724904574675183108148) (lf 7084324430306089467934))) (node (node (node (lf 92919001325701) (lf 8855392013067104190508) (lf 92919001325701) (lf 92919001325701)) (lf 1062944631225090188) (lf 1008925627905638552) (lf 3211577)) (node (node (lf 79724123619464) (lf 109964048269376) (lf 79724123619464) (lf 79724123619464)) (lf 3691307031) (lf 1990887) (lf 6641602564839673528336)) (node (node (lf 6715326495144419672198) (lf 127552744914956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 17114325167) (lf 132507057823917) (lf 7084261378811794538524)) (node (node (lf 1026919682631049348) (lf 8560262118987189125158) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1089988771796639890) (lf 140204310323383) (lf 8855301933377975222302))))) (node (node (node (node (node (lf 1161938600137375748) (lf 116558836432926) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 100617059377319) (lf 135253084520516) (lf 100617059377319) (lf 100617059377319)) (lf 64327135043605) (lf 1112522164304265398)) (node (node (lf 110512261177481) (lf 123156845821996) (lf 110512261177481) (lf 110512261177481)) (lf 3154436111) (lf 761939) (lf 3350935)) (node (node (lf 9731932296) (lf 116561118134336) (lf 9731932296) (lf 9731932296)) (lf 135801968418983) (lf 7047258149) (lf 94567664025616)) (node (node (lf 7896026205551422750854) (lf 91268994875406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953567420) (lf 131957302001836) (lf 7084306414808068325404))) (node (node (node (lf 4630683653) (lf 94569274638376) (lf 4630683653) (lf 4630683653)) (lf 2751782921) (lf 9003002018649834406084) (lf 70926084087873)) (node (node (lf 24740957921293) (lf 7896071250339426730030) (lf 24740957921293) (lf 24740957921293)) (lf 7583686701) (lf 761885) (lf 3490145)) (node (node (lf 86321931657363) (lf 139652204838996) (lf 86321931657363) (lf 86321931657363)) (lf 4362510377) (lf 1892455) (lf 105562780467216)) (node (node (lf 972861642219094152) (lf 140747421515796) (lf 972861642219094152) (lf 972861642219094152)) (lf 1892553) (lf 17114718383) (lf 98966515908636))) (node (node (node (lf 2617368583) (lf 131952670539816) (lf 2617368583) (lf 2617368583)) (lf 92919873962120) (lf 16577650899) (lf 3293449)) (node (node (lf 774704907479523460) (lf 105565196386356) (lf 774704907479523460) (lf 774704907479523460)) (lf 11216124825265393434640) (lf 1827031) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 90169080578056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094074925) (lf 1892519) (lf 86871619387416)) (node (node (lf 1302559) (lf 140748629475366) (lf 1302559) (lf 1302559)) (lf 15638012041) (lf 140753663541480) (lf 139648446742556))) (node (node (node (lf 79791760605869319544422404) (lf 100067101294636) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1417261) (lf 123709622509781) (lf 3178789)) (node (node (lf 96217938911367) (lf 109963377180726) (lf 96217938911367) (lf 96217938911367)) (lf 64324987297813) (lf 123709958095064) (lf 7084261372214724771856)) (node (node (lf 100615985504407) (lf 81373255860236) (lf 100615985504407) (lf 100615985504407)) (lf 4228243487) (lf 1080992018976014504) (lf 8265006119719660945432)) (node (node (lf 95119098552453) (lf 135254426697816) (lf 95119098552453) (lf 95119098552453)) (lf 1826959) (lf 134706416615604) (lf 7084333437505344225310)))) (node (node (node (node (lf 1138823) (lf 117658348077086) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 140751984918616) (lf 127005875314855) (lf 127005875314855)) (lf 134704738771155) (lf 14093889002892771967038)) (node (node (lf 7379454313395251101828) (lf 139649520484396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218744414351) (lf 1810643) (lf 3457357)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 855784546461073558) (lf 6778560549) (lf 95667175669776)) (node (node (lf 48929945346069) (lf 8560036925811680657422) (lf 48929945346069) (lf 48929945346069)) (lf 17181450430) (lf 13503584176538450182190) (lf 6420241642551826022428))) (node (node (node (lf 11074084997) (lf 9371729708147047514152) (lf 11074084997) (lf 11074084997)) (lf 335909) (lf 9003002017000365523092) (lf 141303419248833)) (node (node (lf 86321394720907) (lf 109962840309806) (lf 86321394720907) (lf 86321394720907)) (lf 7583834159) (lf 123160135106716) (lf 3211625)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 1405158271601672216) (lf 7986864231) (lf 109960827043856)) (node (node (lf 118757524668552) (lf 130851950936086) (lf 118757524668552) (lf 118757524668552)) (lf 1761415) (lf 7584211053) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 8855220876281263800364) (lf 11208302727) (lf 11208302727)) (lf 127554691580040) (lf 53332287348821) (lf 3277077)) (node (node (lf 87420906365067) (lf 117659824472116) (lf 87420906365067) (lf 87420906365067)) (lf 7717953587) (lf 1826975) (lf 6420151563962208682000)) (node (node (lf 7822230220957683957892) (lf 127552476479496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953559213) (lf 13282128667113555558440) (lf 6420241640352802766872)) (node (node (lf 10551960982613777367054) (lf 140750642741316) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1044953874296242312) (lf 16577896691) (lf 8855193846986918133790))) (node (node (node (lf 92918464454791) (lf 7896071249239915102252) (lf 92918464454791) (lf 92918464454791)) (lf 130303739125925) (lf 123709622509721) (lf 3309861)) (node (node (lf 6420178585566483398790) (lf 117659958689846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 846776247694688404) (lf 140752589652184) (lf 6420223621556246741008)) (node (node (lf 118209782161559) (lf 127552744914956) (lf 118209782161559) (lf 118209782161559)) (lf 12953575599) (lf 15906726059) (lf 116558433779736)) (node (node (lf 99517413499013) (lf 140753327095916) (lf 99517413499013) (lf 99517413499013)) (lf 5839167571) (lf 2023543) (lf 8855247890182446678046)))) (node (node (node (node (lf 1089541) (lf 9372026940224896368670) (lf 1089541) (lf 1089541)) (node (lf 1035927981531660455) (lf 130857722298476) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 134705007239381) (lf 1153061708850118878)) (node (node (lf 1006739467) (lf 9371756733043346669614) (lf 1006739467) (lf 1006739467)) (lf 855780147877691534) (lf 1728715) (lf 3490135)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (lf 1107989974220062870) (lf 15638241445) (lf 7084360451406527102992)) (node (node (lf 1677893641) (lf 82473304375316) (lf 1677893641) (lf 1677893641)) (lf 125908377215173) (lf 132507192058031) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 335881) (lf 103367511432038939215151126) (lf 1157564758318907584)) (node (node (lf 95117487743109) (lf 117659421818926) (lf 95117487743109) (lf 95117487743109)) (lf 4362444817) (lf 6510338079) (lf 3277173)) (node (node (lf 117108525703317) (lf 139654083887216) (lf 117108525703317) (lf 117108525703317)) (lf 1548467) (lf 16577798375) (lf 123154966773776)) (node (node (lf 1279072875734867980) (lf 107763145932836) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 48933166948361) (lf 8657969257) (lf 9371810766343270563868))) (node (node (node (lf 1171591) (lf 7084360466799689891884) (lf 1171591) (lf 1171591)) (lf 7181017131) (lf 53332287348761) (lf 3391773)) (node (node (lf 96216999387271) (lf 1474612) (lf 96216999387271) (lf 96216999387271)) (lf 12282388627) (lf 1585320401457348696) (lf 9371630615761105649680)) (node (node (lf 47830836387863) (lf 107761266884616) (lf 47830836387863) (lf 47830836387863)) (lf 12684992669) (lf 132506789388489) (lf 7895990173451506008088)) (node (node (lf 122058542669966) (lf 1949806) (lf 122058542669966) (lf 122058542669966)) (lf 15772246155) (lf 1108019665060905138) (lf 6420241643651337650206))) (node (node (node (lf 84122371432581) (lf 109962706092076) (lf 84122371432581) (lf 84122371432581)) (lf 130304812884109) (lf 119311307448473) (lf 3178801)) (node (node (lf 1140973577) (lf 139650191573046) (lf 1140973577) (lf 1140973577)) (lf 9002857884217955877012) (lf 1925349) (lf 92368640737296)) (node (node (lf 100615985488007) (lf 8707601870102859120652) (lf 100615985488007) (lf 100615985488007)) (lf 12819292319) (lf 1941613) (lf 139648178307096)) (node (node (lf 1026919682631073957) (lf 129753513033766) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16309215443) (lf 140204310421687) (lf 8855256897381701435422)))) (node (node (node (node (lf 4630585349) (lf 6641602578033813061672) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 140753998184566) (lf 1384489) (lf 1384489)) (lf 134704738771093) (lf 2105473)) (node (node (lf 11476787339) (lf 100067235512366) (lf 11476787339) (lf 11476787339)) (lf 1071961176664227982) (lf 794717) (lf 3318163)) (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (lf 3691421721) (lf 16443547845) (lf 100065222246416)) (node (node (lf 84122774184073) (lf 134150351650836) (lf 84122774184073) (lf 84122774184073)) (lf 125357748953220) (lf 17114718443) (lf 8855220867485170778140))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 14967054551) (lf 3449251)) (node (node (lf 702640716170477700) (lf 139649654702126) (lf 702640716170477700) (lf 702640716170477700)) (lf 7583834153) (lf 15101321431) (lf 3187075)) (node (node (lf 99516339626117) (lf 8559928836122088685576) (lf 99516339626117) (lf 99516339626117)) (lf 1466539) (lf 1958119) (lf 139647641436176)) (node (node (lf 120956816359564) (lf 1359910) (lf 120956816359564) (lf 120956816359564)) (lf 15638012101) (lf 141303419347177) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 9371756731943835041836) (lf 1122313) (lf 1122313)) (lf 11745452171) (lf 48933972287513) (lf 3408159)) (node (node (lf 11745239183) (lf 7896071254737473241142) (lf 11745239183) (lf 11745239183)) (lf 1482805) (lf 1585337444088905816) (lf 9371648630159615164432)) (node (node (lf 87421443301523) (lf 134149546344456) (lf 87421443301523) (lf 87421443301523)) (lf 4362592287) (lf 1080992019110461640) (lf 100065759117336)) (node (node (lf 10773348923201055662084) (lf 127557845188696) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 12249124504285399777292) (lf 1675403389523623988) (lf 8855211861385427648542))) (node (node (node (lf 110511187370117) (lf 116559775957036) (lf 110511187370117) (lf 110511187370117)) (lf 1062952877763674252) (lf 977398781112287384) (lf 3277113)) (node (node (lf 79724123619464) (lf 7896161332227578953792) (lf 79724123619464) (lf 79724123619464)) (lf 7986405415) (lf 1990891) (lf 6715389541134645952528)) (node (node (lf 7895918115861830975622) (lf 129751768203276) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 17114325151) (lf 131957302051044) (lf 8855148809891132719132)) (node (node (lf 10846928735012546469894) (lf 8781623047872106397734) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1744981) (lf 140204310192311) (lf 105563719991326))))) (node (node (node (node (node (lf 1106053) (lf 116558836432926) (lf 1106053) (lf 1106053)) (node (lf 96218610196615) (lf 127557845188696) (lf 96218610196615) (lf 96218610196615)) (lf 102762089264516544363790356) (lf 1144050110474928310)) (node (node (lf 110512261243017) (lf 131952938975276) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 680011) (lf 3195205)) (node (node (lf 1543675923) (lf 9371900858127027437632) (lf 1543675923) (lf 1543675923)) (lf 135801968418967) (lf 7315693637) (lf 9371720687753653223440)) (node (node (lf 1253401) (lf 1163278) (lf 1253401) (lf 1253401)) (lf 140750441922748) (lf 1957999) (lf 8855193845887406506012))) (node (node (node (lf 4630814725) (lf 7084333443002902364200) (lf 4630814725) (lf 4630814725)) (lf 7046766631) (lf 8117540287063797563540) (lf 141304358904033)) (node (node (lf 1946296333) (lf 8855301942174068244526) (lf 1946296333) (lf 1946296333)) (lf 4362461225) (lf 15101305045) (lf 3514795)) (node (node (lf 99516071190675) (lf 131955757547606) (lf 99516071190675) (lf 99516071190675)) (lf 4362510361) (lf 7449944167) (lf 105562780467216)) (node (node (lf 118757524684948) (lf 91269531746326) (lf 118757524684948) (lf 118757524684948)) (lf 1646727) (lf 9372026984762366017710) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 1376296) (lf 2617434119) (lf 2617434119)) (lf 127554691580068) (lf 16577650839) (lf 3244303)) (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (lf 11216124835161132302352) (lf 17114587351) (lf 3408255)) (node (node (lf 7822122132367603810436) (lf 91268592222216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094074909) (lf 62129453998121) (lf 6420223625954293252120)) (node (node (lf 1288081172555022350) (lf 1605700) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 119310502109321) (lf 140753663525096) (lf 6346436652957855711262))) (node (node (node (lf 79791760605869320014209030) (lf 100067101294636) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 3020201997) (lf 119311441764553) (lf 3195173)) (node (node (lf 10671480967) (lf 116560447045686) (lf 10671480967) (lf 10671480967)) (lf 134702322573461) (lf 1153045214564942040) (lf 86871082516496)) (node (node (lf 118208171548823) (lf 107761535320076) (lf 118208171548823) (lf 118208171548823)) (lf 8523341871) (lf 7449976939) (lf 105563317338136)) (node (node (lf 125905692598437) (lf 140751984918616) (lf 125905692598437) (lf 125905692598437)) (lf 1958031) (lf 134706416484532) (lf 8855220868584682405918)))) (node (node (node (node (lf 1204359) (lf 9371909846634584522782) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 129757942218856) (lf 100617059360903) (lf 100617059360903)) (lf 119311307530389) (lf 14093884494345342271550)) (node (node (lf 7379454317793297612932) (lf 7822230230848925761582) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 131403384971431) (lf 1810635) (lf 3391829)) (node (node (lf 12013723795) (lf 9371909865326282195008) (lf 12013723795) (lf 12013723795)) (lf 1107989974220161190) (lf 15906709733) (lf 95667175669776)) (node (node (lf 1677910025) (lf 118756785979406) (lf 1677910025) (lf 1677910025)) (lf 17181450428) (lf 16175194347) (lf 6641602571436743295004))) (node (node (node (lf 13221568645) (lf 8855247895680004816936) (lf 13221568645) (lf 13221568645)) (lf 7046766629) (lf 9003002018649834291348) (lf 141304291786976)) (node (node (lf 95117487743115) (lf 7896161322331974303790) (lf 95117487743115) (lf 95117487743115)) (lf 7583686673) (lf 1826911) (lf 3285391)) (node (node (lf 117110136283283) (lf 1835104) (lf 117110136283283) (lf 117110136283283)) (lf 516157) (lf 7449927719) (lf 116557896908816)) (node (node (lf 1279055281468375052) (lf 118757322850326) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 126458200129670) (lf 7584211049) (lf 100066027552796))) (node (node (node (lf 1122439) (lf 95669054717996) (lf 1122439) (lf 1122439)) (lf 127554691563656) (lf 48934106603593) (lf 3277079)) (node (node (lf 96216999387275) (lf 123157382692916) (lf 96216999387275) (lf 96216999387275)) (lf 12282405043) (lf 17114587295) (lf 6641512492847125954576)) (node (node (lf 7822230220957885309060) (lf 8707601867903835865096) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12953559197) (lf 132506789404873) (lf 94568200896536)) (node (node (lf 104464276177038) (lf 1769560) (lf 104464276177038) (lf 104464276177038)) (lf 1663051) (lf 16443662547) (lf 92369580261406))) (node (node (node (lf 110510650499207) (lf 8855301941074556616748) (lf 110510650499207) (lf 110510650499207)) (lf 130303739125901) (lf 119311441666201) (lf 3162407)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 1098981675319574692) (lf 843877) (lf 6641584550441164013584)) (node (node (lf 100615985488019) (lf 129751768203276) (lf 100615985488019) (lf 100615985488019)) (lf 12953575583) (lf 16040943787) (lf 117657945423896)) (node (node (lf 125906229502117) (lf 140753863966836) (lf 125906229502117) (lf 125906229502117)) (lf 14430150867) (lf 69826975031351) (lf 98966650126366)))) (node (node (node (node (lf 872488965) (lf 1294366) (lf 872488965) (lf 872488965)) (node (lf 1035923583082487942) (lf 134156257230956) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 121510599237781) (lf 1153061708849987774)) (node (node (lf 9597722763) (lf 7084369475098456277038) (lf 9597722763) (lf 9597722763)) (lf 1071961176664260774) (lf 122060556353738) (lf 3211609)) (node (node (lf 29139004465171) (lf 139650862661696) (lf 29139004465171) (lf 29139004465171)) (lf 9076653868811560468630) (lf 16443613413) (lf 98965710602256)) (node (node (lf 48929945329673) (lf 107762072190996) (lf 48929945329673) (lf 48929945329673)) (lf 117111478853765) (lf 17114734831) (lf 94568469331996))) (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (lf 860201) (lf 12618104422856315822102) (lf 141303352131776)) (node (node (lf 95118293082253) (lf 131953073193006) (lf 95118293082253) (lf 95118293082253)) (lf 7583834157) (lf 8523604055) (lf 3162487)) (node (node (lf 99516071190661) (lf 2080894) (lf 99516071190661) (lf 99516071190661)) (lf 1548459) (lf 1908967) (lf 131951059927056)) (node (node (lf 10478164998020038557708) (lf 1343524) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 57729259970569) (lf 132507192107241) (lf 116558702215196))) (node (node (node (lf 11208417415) (lf 8855247897879028072492) (lf 11208417415) (lf 11208417415)) (lf 11745468587) (lf 48934106505241) (lf 3473693)) (node (node (lf 9731956871) (lf 139650057355316) (lf 9731956871) (lf 9731956871)) (lf 16308953267) (lf 12987084341976450695256) (lf 5829873768000938803216)) (node (node (lf 47832447000599) (lf 118756383326216) (lf 47832447000599) (lf 47832447000599)) (lf 864795044384964764) (lf 132506789388457) (lf 95667712540696)) (node (node (lf 999903581552427150) (lf 1998964) (lf 999903581552427150) (lf 999903581552427150)) (lf 5033730061) (lf 2007157) (lf 6641602572536254922782))) (node (node (node (lf 92918464454789) (lf 109962706092076) (lf 92918464454789) (lf 92918464454789)) (lf 846771849111306380) (lf 123709622395033) (lf 3211569)) (node (node (lf 1140957193) (lf 7896107289032050409536) (lf 1140957193) (lf 1140957193)) (lf 1098981675319459988) (lf 1990885) (lf 92368640737296)) (node (node (lf 118208171532423) (lf 107761535320076) (lf 118208171532423) (lf 118208171532423)) (lf 17114325175) (lf 7584194605) (lf 139648178307096)) (node (node (lf 1026915284316102788) (lf 130853024677926) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14430134419) (lf 135805995245751) (lf 100066161770526)))) (node (node (node (node (lf 1409392645) (lf 7084324435803647606824) (lf 1409392645) (lf 1409392645)) (lf 2751782949) (lf 134705007206597) (lf 70927023743073)) (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (lf 3154485289) (lf 6510321693) (lf 3375457)) (node (node (lf 29139004465157) (lf 117661971955796) (lf 29139004465157) (lf 29139004465157)) (lf 4362526761) (lf 16443547813) (lf 100065222246416)) (node (node (lf 119307280507017) (lf 140747421515796) (lf 119307280507017) (lf 119307280507017)) (lf 1026937276696404100) (lf 17114718439) (lf 95667980976156))) (node (node (node (lf 1006706695) (lf 117659019165736) (lf 1006706695) (lf 1006706695)) (lf 128104447402149) (lf 16577667287) (lf 3547567)) (node (node (lf 774698310208405636) (lf 139649654702126) (lf 774698310208405636) (lf 774698310208405636)) (lf 7583637521) (lf 1843423) (lf 3219847)) (node (node (lf 117108525670533) (lf 81372987424776) (lf 117108525670533) (lf 117108525670533)) (lf 104466222563498) (lf 16040911015) (lf 85772107743256)) (node (node (lf 120958896808084) (lf 118758396592166) (lf 120958896808084) (lf 120958896808084)) (lf 13490495625) (lf 1153054011731837160) (lf 131951865233436))) (node (node (node (lf 40133852274697) (lf 7084369473998944649260) (lf 40133852274697) (lf 40133852274697)) (lf 15772016811) (lf 53332287234073) (lf 3440927)) (node (node (lf 96217938911371) (lf 105565330604086) (lf 96217938911371) (lf 96217938911371)) (lf 3557072917) (lf 141302345490649) (lf 6198817656675055681552)) (node (node (lf 100615582834835) (lf 135249057988616) (lf 100615582834835) (lf 100615582834835)) (lf 8523358271) (lf 1080992019110461608) (lf 100065759117336)) (node (node (lf 10773348927599102173188) (lf 129756868477016) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1958091) (lf 134706483601589) (lf 94568603549726))) (node (node (node (lf 110512261111941) (lf 116559775957036) (lf 110512261111941) (lf 110512261111941)) (lf 8707709974640019669132) (lf 1008925627905540248) (lf 3359035)) (node (node (lf 79724123619464) (lf 8265096213702441074752) (lf 79724123619464) (lf 79724123619464)) (lf 7986405399) (lf 133056612319460) (lf 7084324422609508073488)) (node (node (lf 7896026205551489900690) (lf 134149814779916) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 9371810785588483047582) (lf 1080994218402152620) (lf 86871887822876)) (node (node (lf 10847144912193109426215) (lf 127556503011396) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 64327403610181) (lf 1144050111280365782) (lf 105563719991326))))))
set_option maxRecDepth 524288 in
private def p23146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e635e863889131a6c24443318d020cc2002c63b000918e631c80048aff13f42bf4b6988ca2c02583c059160d008e119802296cf0db45294a9180a62a4253cc05714f12a662658a988c9f1504327443586ee10d2531c05b14c52d960ae801296c703340094a5987662962173c2e7067d0a061e9849684f709ec19b828096c3123c1f54b5f805e2d7628e839c96b7166c2e04b5984ea0cfa5abc02516ad02ee00880ba9577089c55d4b31878610fc5874a498a322cd2341c3731491196632c83310d4e1a0a339c6850ce52aee14385af15752966012854d14b22d5a328c5f11662194253cc30b14f11a3e360868e96af140c5894b55821a125a590cb210bfd2bc62108af096a7015c1858ad896a3145c5304b4f8032065c0324b4d81c6004a5a5c09b092d2a662d28a9896931a1c0324b479586018a582c0591609103e207849696870f9424b464f80b2111c1d7458d808e193a2b3c0390739080e297828b0ace080c5a1858c967708a4020853116752a7e2598a9e8cdf19bc1624b45834200ac0474b438ce61a143584b418c4e2cfe26084e88cff1b1433f833089c712fc2714b3d834200ac0454b3b80d2172c2f88b310ce52ce620e8480885f00ac044442b885612342174ab9895606f2337cab90cdd2cde1b5830d066a0e1259ac03507392cce2e98600960b14dc1e08b04952b0ef41ce43098a6a0f0454a4305860a0c2419f4b318d0a1aea35bc6bd0d6d2cbe29b83bd0a261582565c04100d314c4565406780ce00040344b2d963a15f2595c0dd02052ca632a865c8d7f0f9c08146878d7e1a1a593c1b902992c96298830304050806142820096470df426781d2964313f42d34b1f850e080258ec4fd0bc52c6e28483ff07252c661df8ab6962f11a458ac3ef08912c4e20083928d3b12041d1847a8c8b1a743224b118096023a587c541062b013c1d7431386260ce418a4b0d805203e43034b0b8a221582584c5e305a6161235cc3711455191e35c8646960f13ec582c441075d1abe005800702f519c6003817c8c9f041c0c582fb0406056c33886af0c9d2c0e1e5809085ef07a40a182f385ee0cd41794b01894e12f42724aff80b6297257ec1670992112257dc135095610a257cc4bf09d1299626585970c2906561bd8a64830706540cd899a82ff060c007817e93df0c9457a499f933e08ec11889b8933f2534119894485cb27bc4dd82e5133d2bde01981f295eb1d6c19588c48bd717ac4cd818b135517ae0cc81931329179e253847109c916162f584f70bcd16062c284f50b0129060de810914812bce29081fa95e3104c24b4aef812e02ea576c5cd0bc92bae26181d495d303840094ae786e60c32572c10902f92b8e27984f50b4d2b86084814a95bf15a42c14add812e03b256dc4c5092d181e04b80be8c07180c27d860695ab04b456a4ad98a86086a56bc36d14d113b625383a089d713b424584ea95ab12ac0df4ad384f20a0412c80bc94cf0de45334ad186da169a567c09701790fc61f885d4959b09640094acb85fa080a564c36d07092b1e06b81028d6b19ac35786b4958b0b3c19f4ac39472190221dc11108760fea560c53f157f013410b4abd80922aa235fc6bf0c8519e635c86789577152c10086ab94721aaa55cc6bd0ce92ade017839e956b13fc2e88496956714cc2af421f9566270410f89b8956708bc11389b29563012c0454aaf846a1b2a556c4bf09c92aae2e7849680470b7c282802303bd153628183b30a992aa612b809d01d92a9e4b480f3130d2a9608481469547059c26481d6818b133c1be86188183030400480c4947b0dd451e4435898e17f430b438f86c2054c0e4438d89361164269414f886a18f432f41498292002c0a74093871e0ccc1c640918126001c0484aa180720e6a54fc4d9153b183454dc6c30d3d2a661bd861a952f144c1cc4a95887e0eba549c411083e125a540c30b15012a4604e828d01d92a3e16b833e951b0b3c187467b8cce19ea545c01102f92a2651280a90f2919f6357867c950f14641cc4a858a320e82541c52100760e72333c6bf0ccd2a062e6860494ff042c19f4a7194b20e4a34cc6af0d311aa617188c88cc70794009463f8cc6136431f86a88cb729c432d4a7d8b0e0a6a53dc21b0a7e150c30d4a798a86086253bc10902f529d62548a2694e703ac14d4a718d8a1a7a537c13f025a004a536c1290272004a535c0eb14d3095c14d4a238956288a533c4cd01d60752532c4cb0b4a1862531c54504351a261a7838a8c9b048c34486af0c9929862e685e294bf1afc3434a5d8a8a0862348c6c50d211a5632a86a08d271a9c34a463d8c7a1a4a34bc34f0381118e23186870d7e1a5a52dc1670355296634386bf0d59295e12b829694ab14d42ae456589e618022b1c56309e61592529c34d0709294612b827c8cab1b0432a4a4f83c629361a8827694970fb421a4a49859e291e12b8351067d29161a98a43826606fa520c1c1037a0d4c0a54a3f827606b251ec16503a528ee28e839e94731af43374a3782d206aa51ac109002528ce1f7842894631b1432d4a2f8d92198635386608d871b143614a2d870a0cd41874a2b86960e12514c35104f1289e1aa81c0944b02ac0538702944704d40df4a2189fa13e40e9816702ca181250fc49f068606ca26ec4b506ba072226dc0870359120e26e848309b5) (q (ReplayFast.packedGroup 6 0x8e4112898c927724ec113893c99ab05540ab87f699a720a41558834965b145c5964cd180a20612353c50307661a9a0eec0270a1a0772667c05500253336019801297ef00cc5fb40fd806203f2665c16d034d2fde28d827303ed2b0e2878bda8d0f1a1c5a742fb844a0a140c782fb17ee2b0c0fe4cc98062030a663c4bb03952f6602d8bd8944b289436d4489850a1bb21ebc3d709112d1e29c855e8e4701045a38b1e8e171c2c38086ff054a1c8a380c2a1055a1c02385c6f90e160adc384429d806e0a72662c4fd0b05330e0f6827680cb08a40cd8064998313e42c14cbf88320bd265ec4b5192932ee1df83bd049132e60aa81c6996f02ac0da4cb5827606a2659c4590e5532c628c8517084932be24f8c1e995b05c40bb8012853b0bac14e4cab84ba0a6a654c375099205e40e94ca7893e0292652c37502ca073a0e8c4c902ce0742651c4c902ce074a650c37502ea073a64fc49f014a327634a84d69937127c0528c998d2a136264bc4950926112264ac1cb1927196c26b4c7b88d231ea052c349014a06d2400c4b3096a2002648c2050531323e05180c702013236036810288130fb4228840899172c241764c8982660bca643c48b091e3172642c08102090a7628f81fa85330a7419d8298990704d455c4c6786a6319a640c0dd0b360a6a63fc205062531f63138c798b3231e2463c8c70632239263dc135084d31e61bd861898ef12a45224c758c5a13aa639c3f7022531c6015808c839b12ec1b485ef03990e261a5838898df014c1094c6d8c9e1b041874c6b86d212ec3064c6987a60282633c133037531961b68a2a98c712a45564b3f89522cfa630c34b182907360ac860f145e073259fc62b167d29f60638a7c98bf12a457c44e7894e139a62ec59b01ba0faa62dc4bd09d1311e1e98c4698b317d42fd8c578af615e427f4c5586be182a629c36b0709314606e8294986b0d5405b81bb024a04c40358081159a30d2624c0b51891313e12b80dd0b4a0dec14d4c4d83c60bb2625c5890c1931260578012988f03440504c4583c60912621c5ed02a20c4a105c20b061930fe2548c3e9883189c2754c3f94ea06fc01880b1024a004a61ec59906f60a5c029829a986f0d5461b4c3b87e6044a61cc20f01aa0a5261bc4a9181130d605b81bb04fa09dc0988c338a3607e2618c071035530be0f182ee985b0d3460a4c2b875613fa614c46d1559309e253847315593096254862d15f1308e2618a3c98170de46054c2186d2182c51781ca924f17bc4934c1f823206ca60ec33d04f1306e1c2833b04f130661b8862b0715305e0a081be982b0db41c54c1386da0a6a608c40d092d2e562548b94981f17bc305449189221092273c4bd09cd30361a284a1015606de09081b69817036457544e788ca139a349c6930d91302605b81c0980f09dc12d857c980b00e45bb441d883a1612601c1510bda0c42600c20505292ffe28a81f48d2f12a434b4bfd895207025fdc51517f300b40fb4b85878a2e125fbc03f01ea018a51ac05114692efe0298bbe969300740cd8b1b96922c6a5ccc40517312cee0298b3a803300641da8b1297eb00cc0fb4be98a422fa2196c38306592c9e0188b2697e7085c341821897e300dc28f82eb03f12fbe01a839a97db148401d83a097d70dac515456f84c60cfa2a5c56f04c5008628285270b5e152c0104be980760e7a5f3c43d0872125a033c19b00cd2f96135833e97c7106c5504a3b807228ea5e4c23f17912a562898a9496870f845a14b1f8a5e2c7a5efc2e117bd2f86288855c97bf142c0ef4bdd859e0c425edc537078215825ecc545042d2f5e026808e97ab067c55840218042099c0ee4bd3859e0dcc1884bd1891611225e7c515078a2f3629b85609797058408946ad8a2a07da2a6c22704021aac2a6454b8cce1ab42a54adb87de2b6a33dc49109c9008e16f80230cf60cb25c6c53317192f2629c85150432085c0fc868303ed2f1e1a68385178b0cec13e4bc38a4207da0f9c02d03e52f063998735089a1cba5dfc2930a7f14fc10d4b3b85262cea5dec01302de03b25ddc20501d605fa20bc3f90ba6044a207c417081d2a062a18a80975f09bc2b68bae870f0dac1c34bb98a86085a5dbc4550e652ed612f84fe9767124424a83ea8847108c1d04bb189f215f25d7c09904c52eb61b8838a97570dbc1c546c586de1b125d4c50f0abd2e9e1bb833e974b129c2134ba38ba218125d0c4cf03a92e7e0478b9d805204025cdc12f02252e662848392800b00140654b97892613a25cac34f037d2e4e1ba81ce97230fac04d80bc971f0b440894b8d8b761572323c241009a0232002c64700092e2e24984e49477108c51d4b89805e013c1d78b8789e60e725c2c04f0d792e0e26781d697030cf418b4b7b899a0742538cb7b0a0600945384b7f8a260e725bec3d307d52dee281854a96f314f41d74b778a320e725bac3d300252dce5b7856296e302b40094b6f8c5a024a5b6c37515d52dae25481bc96bf16ec2b14b57955a12fc5b04b3b8a7e085a590c4a715f12aee266837d03a927be0be818106ea1b1626681d48d8315141d746bd8a6e0eba359c3bf16bd080e02282028d4f14ac55d46a58a762c8234dc2fd16751a361c089ee8d170ecc5ab46858d4e1a92324c6850c911a06359868c86631b04198463b8d821a2a244c6c50911) (ReplayFast.packedGroup 6 0x385e018803305e5168e2d1829a9c2b132c66f848f07a6355a2a5c09d0a95384e2ad85c49c2319540524e0f8b9a15942f14dad899a36b22ebc2f10a3e2aac2f144098bae04542044c2b87d60f446154bf58a3e2fd41764c0389760da451886c31805147e176851f05e138361a9813d05e600cc0dd4e0b87a602fa105c375041534ae1678d2a9c1328c46174e0785de146c6b1404d848e093c026821a9c0b18746714d9d826e36720bdc05102f5380e09782f08a6b0dc429a4e018a72086a6ffc3711bfb18a41c44dfb95ba001c5774df986de07526fbc4cd147937d61b78a2a9be734dc19f4df18a2e14442df45358c521862299c5330a6912e61f6814f8972053a6ebcadd000e2b3a6decdd7005236f26f7c16316f537b62518343023606ca2d1c5a304320a526cbc5ed02a2365a249c4931bd702c40504de995d22dea6f3cc571bcb358427f4de38c5e024a6f0c61d012536561b484bb1b2a31aa6efc5a51532150c6ad4a2f86d228ba6eec2cf0619376e0e9805103a937661a8813d017206ea6ebc029011137361a88dcc9bab36d4025817a9ba7154427f4ab39566157c29ac5350c3537465548add04f9373e014808a9b9b07bc28882ee9b971b1c25b4dc9809202346a2c00901d926ce23481a6929b12e41b484b702b236524a2c3651a8908c64a28231045226ca4a2c9470442251211dc23b045608a44a6423b938208ec4a34ce582ca372467241d7899a2ba40eb83eb02c62dd26d2c4cd03a636940ea4dc98622150c10b8053039d371e1a881ed027a0bb26e2c04b0301370e0148276945f095c14a8a57018e161c5178cc69b8307bc60e4dbf801606026dec00d017936ee1278247009a2b6229fc04d0a7d35162c48d45145f28bc635420b82ea082a539c25714e530d62bd8c3494e70de45394db98b2e1712699c4ab1a6536de26283770bfa36ba5d0c4cf06fa2e826dac2d102120bb26d9c33d05e936c62fe861a9b5f165c30d4a738b3629ca6d6cae903a936ae0b381a69b531314360460f8bda161c3074da783c609ea6d2c15d15d1368e12f8d609b430cec30d4d9f87a216742b94d9d83d20bca2d0c37b0b420a5c2a18d348c33165c30c4d9b826e0bb26ccc04900a206926cbcd111b2b28bc0e44c039a22300c0e44d9382760b446c24d918b3203126c7cc6b14fa331a686c1671a1929ae2d28a6a9b1b12645224d8b84b60cfa6a2c4bb1a892d960b18b649b1301240464d87806602fa6c2c15d18752ba60738ae88c33132c30c4d83835a069c025808c8d671acc2134afb88d20fbc57d4d8186ca072a5a6c0e9169903961688a4681bf039406f441786a60b44095811305e2105c1f985e29aff07a40094d2d81920d946964d7d83da2b3a6bdcadd000e181a13fc3510af607bc13f4d79899e28f26bbc5e305e135d6095813d002535ce2ad8d1e9ae30cf414b4d2f8ab634ba6b7c5551a612e8653d8053174135b619e8337176935ae19e833705dd037e06f80129ad307ac043824e9acf049c0094d6585a617526b1c2ef05e200dc0fb4a6b86f629aa6b0c3d10ae5357e16880129abb291c16984fe9a6317ec6984d5b852e355414d4d598a8218126abc1bf1aa607025dacbb5067d355602982189aa700c405f4c598b2e132c1bb8c590c3535460f182489a9f0e841e64d4d80a609226a5caa915ba293a6a4c37b14d1351e169833e9a8b03240e54d4389ee13cc3024d41867e096c27f4d3f806a0e8269ec66703b534ee26586149a7301341094d37813a098a69ac4cf06fa186a699c141038534c62fa84fe9a2712ac6894d2f840a021c1264d2d8972072a695c375067d34a61a98c169a4f056425c81c89a4b2f0c0fb802d0799348e2c7859309fd34861a981be9a3f021c66c4cb9898a0faa61ac35103de165612b82788b2316442ca84fe8a9b341c61a452b8a561532391c2250e450bee02082fa80cb01040324c4b86ce312a525c4b114951c06155870098f70fbc63d4c2f897232e2610c4bb1841307e1a38c1e845f0d446174021845e0082589c025162508060228200996f0d2465b4d118976344225bc363096d2e660128b9898130d546044c178956305a540c44315012bae1b78aea9a3b0d3c5114d0d899a343266bc51b19ad108e28e8422978700ec5e14bfb84862fea360c05b0d812bce01d8af29a330da451886c31a31346e1b78ca29a3312ec68881c90bda0544224420986f616841048a569a2f127426c4cb7894a32da68aca83149209da689c1bf0382025c537413f827e070a688c3690c15303e1028ae6896f12dc6074d0f897628c436181c905fe182a66ec4a519b934361bc80eb03ad342e2a08445075d342631184b309ad30fe1aa8c3e9a0f02dc6334d058412165452b4d0389960df406d861b0c9e2e0a680c637032933fe0a984dc99fb18dc0624cfb8962127c26b4b9382f22e4a0a7c14f039133e619d8cf7866609e267ac353144533ce25c8155039133c625a861f09b22a7c34f858714622b5c06381ca99df1334676c0db03a933ae26b8ce99536182a525c44d149530061b98c0099cf133c1be861699cb05941ba830c99c7165c0624ce1867a0cd40f18278983b0d4460e82ee99bf336c1f54cdd814e06d266dc05515b933660f1824e97070df45c14cd7806609cc0fd498d8a3609c40fb44238072108a49ec04b021206740c0493b9276))) (q (ReplayFast.packedGroup 6 0x36fe6df829f8f961f9414f87da90ef06b41268b0503451d4606880d7018e21dc7588d7b161a1d426bdc35313cb35d40dd4877893a134465e8a630d3a27844df8ec3050e1f92181cd870c260dec1ac80c7027a0504314861d09a212746bd8c6702f6298c34e8e1513ca26ac65e89bf06061fda3a8ca631d723b143a888769d8b0a84456c8ad08be1d6275cc44b07463ae448f87470e9d1d4622f87509d871f7c15087ea9d73156c1248bed07993ade75b87d505561b8275bc2a1056a1b8a6c3c13d0b2e132c30d8d8706a6037406b80d11d6e35d469081bb091a02cc6ac80130c9e2e3a6c3c5970996186c1a9813d1b0e13ec6a385f31d6e02740748eb9075d3af625a835d04c5361e6c3844b0b2e132c30d813d1ab2193c75e813318ce069404b8029017d3af609e8d870c5238567568eb09b0f165c265861b06a6385407480e31b0e132c2cb813d1d7a186a760c7cb0fb60acc3724ebf8dc20ac436f4ebd8a82181475dc43f139d3ae61a98d591b0f0b4c2e68d7505ea361c0dd4e158b2e132c30d813d02823adc6ac83530b2e134470a8c670902273a75bc35309fa34dc6a34eb59206116447c4eb3863e1fda758c76708b6240a70cc36519791636297858c9ab30e8c6ac46f3853e0a8c3794ccf8962202a5dac7fd096a237c1b082638c7e072a0f8c44d120504f61a98c17199e2ed4265859706ee186c09e85fb0bea0d4c167833f03e204ac70c8eb104c634c462b8dcd0b813ac666784cb0b2e0f441f541f18996165c1bb81f10c353abe28885c0976b0f4c5da4e298092004a667c59709960ddc30d8353059e0cfc09e81f102560274667476b923e1daa0f8c2cf06a6105a09ec13d03e22ed42478d20976b165c26583ea83e3165c26583770c3617ec2fa81f118ae07b405c827a83e30d4c09e81f1161a06ea3a3c2b105421d1a0f8c3530b2e132c1bb861b059e04f42fa85fb028238a45da81f105ea2d442888b5a9c53001c00480ed016604126dfcb7d1b6b36d43e482a10f8d36d615382b10fa92df625a835d192905060a08aba8ed71dbc229876a882f0bc42e68d32828336fc5be814106fa165c69a841715d20d4c168812b1b6a0cfc13581ba882f38a46a184168df30b4461d414196fa36fc1a9837d0b2e34d416785f50bf61be419f8d8b01ce05046998d7782562b32699c51f1aed05061a981411a6609ac17a85e109fd2df66ec8dbe923f115422d891e8df3165c2658b7c8dd71bac37c82b10dd9206e15a82ab0576206a756c7731d570c844784417882e2ba2714cae905a238a2754c2bb19a53a9e15582b5109d2df65c18b7d02e9383622a890a9b7f3a9c1a9837d0b2e34d474c84cb1576299c0e98ddb01c236fc5de82cf0bea04f428f8e0d1cf936fe2238dbe9d4f165c69a837d06a6132c6fb8a671946288455d8d371d4b351c6ac46eb85420a9c3754ea385520a7c37f4dbf86a606046df812b0375383669484f51c1a2ef26c7c6c31462095c1b98d8e981312ac6044ea181b6074274fc00f000e053274ec08102053a6e1ba8cee9d33036c55d4ced899a0dbc6764e97840a31421a2c2c906890836106824c98f712ac63d4e95895607025d6c34f175935160248d4501150c1e183833e99a33a34668417b9d1a05ea749c0b91d1304c40dd4307860e3a22748ce3b1b893a3e01680889d1b004400780ec9d17091c12280870ab93a2608782da9d0f07a403d824485b7174c16d41b7868e128c0db454b82be152a5fac33917e93a1664b8cb8827f12ac1aa80b9027d39161b98e449d07131468c4adb89562b6a6f7cae91bde004a55ac54115690d1612883450661365e279851b00992eae1b9820506d212ec6078d97061d24b61a78baa910b22142bb892c9d03067c0e94e7f83ce091a6e9c5571ba50e2e1b8838a9cfb132c27f8d310b3e186a58bc5fd162d39ee16b830e9cf3122c5b04e77840a39d61b98a569ce70fe42ea4981930203dc4b04e7185b20cfa737c011001602f2736c011017939ae0f282489cd328c43618d8e9ccf0d1c66e4e658c5e30b20e6c5890399398e03d824e9cc300a405e4e5f89e6169a72ec36f0709396e16a83109cb30dbc1c5c34d0715395e2fe8a989cab156c2e34e53818e30826d8c5cd0c012c9e1bb8db0817700c405d8b26851f08146008299067a0a3a727c3771ca535c67278c0098ff071c0a88c7f181e18446b84e538c3a1862728c2971c9f0cf46074e4d8b3632422a5c2d5181d0a46148854a9c8f09dc28d8e469c9709e4724c0330a2a07e2723c02d03f1391651886c318060cf46c74e438a2a09ea720c513085538fe1a384a3024206ca6c7c3691b1d377e12b8dde9a4f0d846934ddf9bbe169452b4e3d8caa06ca71dc00b001e02222eec03300620bb22eccb29196d13c62ee84f10bb136fe7198dbf017d38e62ad824e9c6f001c0a34e3585e200dc1774e33801a001c05f4d9b83d2366a718c4bb06d20722687c3691a1d331e1b48cc69c1b178c7064e2f9c3600b41764e2d82662fd46334ab18d5e2ac2715c5150a220bca714c12b18e5389e2c380c70531389657f829889f313f427c86049c47150c302428f8c220a3a710c25d18d138665a68e189c3f0f4456d4e1d898e186a70dc2ed0a3e07da147c28f061d05d60ba816f0025168e2d1805780ae0a5270cc2991956083c009430186c612ec68883010391) (q (ReplayFast.packedGroup 6 0x1b8c44b4e0786a209b40f681408ba300842e8808307460f0c5b0c76d139d1746268813d00422d842cb85c101ba12b424e810517ee34fc1e68bd91686087c2e84d3f8a3234fa2e8c3a3004203745ec80db018e165c265861d09a2112c34e85d10c360d6465e87d099170d446454b61804204f42de8e0716c13a960158d67011d36d616882f496c3165c06b84d1095a14dc35e85610a2a14446da80d101ae132c5b08b430c360fdc19c8333002600ac17a4db581a2041470b8c1d0185225e44b87fc853f36d414f4ea386ee17d473d4e078042037406b854f042e15542de80d109a204f425684cb0b2e18a41f083a307820f140828ea3139e07c4752835104f20cec7034ea581863ae401881ac9d4715542a785970066004c5a186ad07f209ac6f345d18c2617446ac83fb02be37726dfccbd1b7d381e12d8ab50c3535be15a82bb104527961d88afe93c30d446d381e30b2a375a36fc9870dbe25a243bcba70c2610fc4f24709834a267a36fc0f112910c2e027802d0119081e32d81c88043165c265830b07d60f4409e870900422a646a482991922081c0608aa710361b7c2e085831d76350a36fc309139d008638486df027a0c2c43b89e1004127f662c8a63049127862cb85c118b2277653182468043165c0608aa71036091c5318021076336dc36040218762093c1e189b713c225ac01089dc90ef1c2436f813d0b2e0c2c26884cb07d60f442de85370ab6155c43b8d6f06a2369c6708ad304f200c44fe4d6f81822a9c659c81b139d21de2cb84cb08f236dc1d6843f14c6186c122833906662cf417647098dbe18a409e830b10ee2f6413f8cb31612087c384883696130d442de853716121582659c5970c5204f418584cb0dbe21dc13f835117b20fac1e983d1074a32cc10f86f5154e178c05e4cb386a216f42aa8ad304f609e4018833d13fb0cec27f82f50b9a186a43bc59706f62a6414c8e25041e0a6c2fd8d6b16a2290a36fc13d0b2e0c2c26884cb07d60f4424a86df03c607ac0608583154e170440d85370ab608fc5fd89cf09fe120423c887705a610fc17585d48dbf165c265830b07d60f4436f8a990532389410785fb1a62146c52146df8996165c1858bed0c5204f42688abb07d60f4c24a849d04fe07bc0f680bd154e206c4e7869d0dbe11e41d68c2b0882004c16989fc8dbf165c314813d099609fc0f783eb07a607b405e8d6f0b8209b462c84950c3a0e9c659801306720d64093811302a21b7c6efc4b5192607226b7c5bd0a6e15841e08d4793be25ac1ec89c881571f7c05480ab0dad34be0168d88974f0b3c5d3499f8122267c60bc83b139d2ed609b812715d120ee3a5845f1075247e22181d28edb247c3b7844d0ed91b9675b86e481ef25a407b89488de701542a084ff0be60eba2fdc597099636dc1bb83af0bf6186a297c9d513a226f44e789c7133214bc52c41f183e2242a185c6290de60c2c063861d093a2ed424e8c1699670e8c1a8859709962792644c9cf1d6a305e75e881696c301542a08445075d2c36093813716991bce268813d095a165c69a84450de52c262888ad304f609e40188db28de7132c18585971a6a134409e84ad0de511162228b4295531dcc22d845f123127f609381128de713e46a183e115690c2e268813d095a132c2cb8db706ee186c2fa85fb13fa0c2c3798a4784ae30d46f3430b8b2e132c1bb861b0bf636dc18583af0f0b01440298ddc861718a409e89fd0b2e132c1bb861b0bea36dc26884ad018e187437980e901c6290c2de8b510182134424e830b089611ec69787850e4a1f1e5be8ebe8f0b1f1c4e88969046e029c3c247c796fa0aec15a87c686170b3c4e787cb148e34bc7038337052e0c2c0d581a700fa359a523c91f1d620ad43a74a438b2e0ddc265861b0b82368c6b746f39d1a1bca4fec59709960ddc30d85f51b6e134409e84ad03a605bc379c3fb168504f61a98c17027909fe13f86f293cb3a9430d41419abe0cfa09ec4cb0b2e04f41a9814116c2290a4e1c1ad0346110423c482b85120a144e1481f86f62a64586829a90371f2c1d187e599661cba3e5c4d117811c2638482ab0f951c2638682bb10551b963ed87e505461b92379c7091d461bcc40f47099096209c15987088dd70a2414289fc8bc7177470b8b090a2e3aba13fc81b0dd505062cb813d04fe0502181c4fb09e6178a13fc4cb07d6123c1e98d211aea0e9c1d6876a8283134434e89ce827b09fc24e80c7027a0504314861d176909fe18189e5027a0504644844b04fe04cc6338d99148e2b7213fcc8906063764762805502820c0c4f2813d02f6112c6ec835309962aa46e88add1a9609fc13b85bd038202245f6848d079a11243b54c898606279424e80c70c3a2df46a349e586a602dc06b80d113c9291e1bd8ddf148e30d40f18c889a8f0c0c6ec8d471d8b0dec0728b4c9a8f0c0c0a086290dbe01546a5427f95ba09fc1a985970c2615046a38de699132c246444eb38e86116c4024d8783c6369c52785bd067629ec1244b0d867a105a371c6e31979225e75987d08f970a9c37b47c99016113440246e396fa0d941b088968dbf1b7c3e582ab05761f2236fc6e30dca0a9c36f47cb8fca0aa43e547518a8201545548dd11a8e315a181c13d028218a42cb861d1b0e0ce41ac837b06060d4c3a8813318ce2c3453188771c59) (ReplayFast.packedGroup 6 0x37438485bd0c5204f401081050aaa0e941d180d101ae036c359817f0e8e09ac19c833b0c26290c6f3426b8b2e132c30d8d590bbe09ac60e47478186050c01985eb0e9e1d1c11887488d67165c26582cf06ee186c2fa8b5106ee030c00587848d5b208c1538d66843312d464981c683af2a0c701408983ae00842cb84cb07d612542478219009e02242148b310786186c185854386720ccc17644298d6610a210cc1d7027a150c356821913ca1bce4c380f50dd708ec37a40f581ea252210cc13d0c52075c2a186ad00420e941d3859709960fac1e983d10b821bac5ec821906f62a6414d82cf1a6236cc19b85e105dd1bae2cb85c109960fac1e9829904fe0d4411d86f5154e02f462b82d30bb91ab62cb86290a6e0f042b089e50a2a0a64584827e8a87075c09e80210a86165c26583eb07a2123c24a85c11962160c6a48bd90d5a1bac11d8c168dd70d4409d81a5084e193c6d08d148d5b2f642e083d3074a0f341d18397017a2a9c35686f3176e08ec37586ec8de7123c24a813b08521b462ef8c568d5b24ec37a45438b2e132c1f5848f092a18a42de8537165e358421384250ac2050c17582e9074e2b4c356827e83af1bcc0eb85430da21c865988a988da335041e18d888a87165c3798629027a075c010861d10ee0dec54c80e90bda29342e0898d0a8608645f98db70182112c06389e508ea03dc24e87c71d8212d45be84d70da21c8434f81550d2210da4c6c0e301d2295c14b856d1b66030410f898c949b03a41848a989487177c1f8498d81ee1bda43bc5971822075c6a086f30c52008426583e100aa103c20a8cdf01da027443b8a4d04fd21de2e0898d10ee1d4630d833905e11c260298eb88de700843a880e90e12022454c8597148616f4379854314f208645f981a70bd636dc4e78bb70e9e0acc3a546f386f62a6452b8297067a0cdc2b686f31d22160a044c13b02860222521c59706f6038c0748a99099617046d18533178608645218ed11a612f0e1bd84cb0b2e170429980e301d2295c14b8bfb067a0cdc5e185611d4a3a462f082f49c07109c17584249ac710ac4cfc12f00251c2601081d70ea203a435680e315320dec2cb87091522150c53c8d5b059e132c1f089e5079a0e5c5788c3b00251c26010875101d21ab42cb85c106f6295c14b856d1a4a2a64379864f133e04ec3844d25879a0e542c146f38a36349437946ad86f6132c2de85330d5a08646db8a430d79358624784950bc2144c21246ad8996165c1bd85331b46295c356859706f60a5c2658533178615842f08d6a9787165c1bd8297066e0cf452b8da3099614cc2aa84ff0bbe358a356c5150d5a2f0c27f81430bbe10aa3a8c1d71a82165c31480210ea201246c4808901da0e9409d83bf013a10ac2f085df1bce09fa3a8c59709961d4430d837714c60cec199833903ae04f46eb8c110c5200846b0827704fd35862e08d410a3607dc51f823b182e0f841e683a515e2379c2ef82f08ea3184c0eb862904fe0d443a84d418012001c0764c118b7a075c3148c10976f2edc3694c1180aa09fc1a88dd08f0b36dc3c2817d1bb9105620a8c1083af0df426581d503ae165c64bc4cb1a6a0df432781d283af165c265837d004218a464b80e701d60e8c6a08d9300fa075a6a0c1d31d1e02247488143059e0bb41a8827e992f325c010837d1a8211d41e683971b4935061d18c9706fa132c01081d301ce165c69a8d411ab2350c0c082d30bbe002c09782f305e20d440fb4d4181d618a42cb85c118b209fa64bc0210c52325a681c5df1c05325e2aa854f06fa132c0e980e701d6165c69a83a3165e0f0464b8d590bbe10ac09d812f0301325e1be82cf0bea09fc5a8c3511a81207e2f984488f7306b40d581270309174624f849b0f7100862658597004204f426885d107d60f4c6b08d0316a2207c2408103020201b403b85fb0186313c0f18a63048e078c1a885bd0aae2e14670822f1baa298464b481f8b2e132c1f583d3010203fc3b5805b1a3e2e8c1bd8c81066e207a767c3330c353b363508655173f21c465b87b296a3165c0108d61099617441f583d3027a3b340278ed30b822e7c767835102022fdc5a883391d4a0bb2769c04f0a6e1584768c5150a223a941794ecf80ea030c0804ecd8ba2040c0104e71810a040a6b0c0211ac2020c2e881029acf20a445482b1109d3586268869d16c30e8c5b04d1f8062359a5d1c5fb14c51dae7438c450185174668f84d1027a12b4738813d004203445d185d1010201dc7148d1f09a212b45a183f70ed6273a5d1c59709962e8c30d83771a3e00842e8813d09a2034406b80dd095a2d0c5318d610b7a09240f481e31d95358619d85c11ac215442ab86bd07ea13fa5d1cd1f0042035c268813d095a2e8a762c5f309fd347e01085d101a204f426880850ab63b1434e824f1a3e07a4765c0c302093b262ad824d074a086a763c655196d3b162ad83cd17da093a75cc4cb14c62ee41bb861a9ce30f8475c4b5186a22d4408280b504de05025a8c07516a136ce28d8e070b05322609b8012974717ec5d1426b8066030c009835104d639c22e8c021027a18a430e85d11911208e41182a110512d4630d814116a23a946d94ebf843e211a644c0db018e1344256849d07c23ae46444ebb87f234ca75ccbe708f12e8e5a18541088a2e8a75bc83b1d5f)))) (q (q (ReplayFast.packedGroup 6 0x97e2cb83a70ab6132c1f583d307a2123c24a85c104be3524233425f8182349412f83bb053d097e1cb803c8413165c10480d101ae0224010813d09a2097c2938533010214ba299c13d00420224104825f0a4e035c06e853308d22e8c35e824c8a67134409e80210112082412f85270b2e034406b852f8a5e11fa221c1e306a20fbc13c8cf9159a186c221841e8a5f0fbc26583e1088210fc20f861b06720ccc20784151afe0bd2293c59701a20374042855b0b82041426583e1082a0bdc061846783c627f212fc13d0412036c04480dd01ae034423380770042097c2cb821d07fa16a429785c116ee273c009812f13aa27444e389990a4e0ecc538452f8412037406b813d0042022406d80d104be17ec233808100ee165c26582430d7a0fbc297841f1c5114be3278ecf1ba9119e09e80210112097c2978467020a02d429946e383c60d442de855704f20e74566812f084d14ce0f183510996165c5d1824d0b7a1af413c8cf907de2b3430d8447083d14be09d8ba31d0e093400986bd07e61042233c13d0042022412f80ef020a030c00a85970bf62e8c4e786af13aa25244de89a903221c8a12fc597010a156c1e685c1072e3b2c0f18c5914c632ea104c46704be00842cb84cb09a208240248b3d0a5e14cc234804909962c3c76787468a671c846a2452f86fa34d4740852e8413119c12f8089004204f42cb84d10df2082423f813b034614cc04b80bd1bae1dac6ce8a81153114ce12f84d108ce082423f85970042022437c813b03460144299835103c6352c12b82768a670084044825f09a2119c104847f0c52165c37c813b0346014422580c70c3a14cc2fd86e2841313442cb813d0042022412f84670df21b940608dd713c215ec12b8209153217cc6f346e59b6e13442cb86290042022412f84670df2112c063861d0dca1b8c0f18da71a9616f46a646e5887e2a62371c49d0dc61b9237cc4cb06fa34d429784691b262ba43608e868a5f247c23f446784be0224010813d0c52187429783c30b2e156c2e0846703c615e42bd824900a6352c1bd8d051ab9119e265846708ea112c06380c10e5a1be45dd824c8df30f841dd840f007a1be45a6472d893a1d24372452f8b2e02242ad825f09960df469a80eb03a62d4c1e1824c84d7029c3bc41c7896a18fc0e3425f84d6132c2cb8089004204f412f835103c614bc6d382770b7a316419d82571b76186a297c597012e02f40a180350856177c64b8dd706f63414523425f80420224135825f027628fc6cc81a70a5e2e8c299c64f153114be10e85970996193c30d833906660bb41218a830a5d097e30e85970c520084044826b093a132c0638c970e5a01240458d45028600bc1bd842b0bc2177c12f8297040a1abc2f587431d7a1d9a12fc37b04be35b42c185330b811cb6135813d0182273c07b856d8e5a117c369403d828607a401e426b81120084135813b09b509ae09e80210112165c2ad85c104d615b43c5807f157a1da23c5c1e3079a09241cb8a910ed32b3c527456d8b2e0084044855b0b8218a413583f10ada01fc3b48b4d05a20fcc097811306f60e8c1df8bbb02fe10ac14b8ea30bc235b23b4c3a3139e2edc7538e0d0ed115b62cb80210112156c2e0826b099634941e684fd07a215b457883a30f160dec54c8297040a35623c5c0551d1a05f42a1c5eb0ee509ae265837d1a6a03ac07080e703a62d4c13581e3048d09ae5a9824d00fe32b45de84f91a86160a0ebc5dd018502262cb84cb011209ac1f583d3091e125401084d103ae1d443c585c1020604040278b3117ee2d142a1861a8f1714dc5978b0b085a04ec0a1812f08fe0eb400947518786040a0ebc5970996022413583eb091e1254010875113ca075c3c585c10f8e04ec10f8c168f8f10a42138a4901fd1e2e29b8d610ac11d46010808904d6165c26583eb07a2123c24a83a507461d442e08cb102060efc3c2c4250ef7177c27f4751970a040a3a4c4b5197a2df41b284d7114a1d4c704869e84df1f6c65b877a84d70224137826b0896037406b80db018e18a430e849d0bf63aba3a3c4cb07c20ebc20a85410ea11b461678377061909be13583c304dd184e009841f85a22e6a14fc58300261784097842c84df04f404480db0c5209ac225859701ba1c24063861d020a09bc2e08bf7043e0a7c24f878a853f0a7c62c86e30fa10a7e6df829f16fa0d94413426f878209ae044826f0b2e037438485c104d62fdc75f426b8112165c13785c104d6035c2fd80dd0e12036c06380210c52187424e841f06a21b44309827702760cf417646d1811218742cb8629004209ac13780d70bf61704068841f01b6031c7038359093a1ace40b8263896a098a356c90d08a623ea20fc0dd0e12034406b80db018e12741f883af07de041420f861300ea004c75284108c27087c75b441f8a362fe2208c2d117950fc62798cc084df09ac04480d101ae008429b8b2f0ac217842158143133d09ae2cb808901ba1c2406880d7004218a41d2826b01f201e41e283bf0b820fc413785e11ac50fc61a883f104ee0cf4566812f05d90fc636883f084df07dc10f86ad106d09ae1f0808901a2035c2658021027a09ac1e68397083e2bc4208810517ee030c1a8826f05ea0ce40a043f19c0e315c19c861307e1107e2cb85c08823107c2088b4284d7008451f85970112) (q (ReplayFast.packedGroup 6 0xf9622583cd10750b4e2888dc0841312cc54e84d6838f11043c5403d807a1afc00a407f8412030a01ec089002a0d2c3dc80d701a200f42de8105070a0ce423385dd049a01fc70d403d802a170429b87b901a2035c1a5803d0ab615541698105083e01fe6ba81d6807b00542e085370f72034406b80c719da0d2c01e83e300421874082838517d60ce40eb85dd1a5201fc6d8872d0df2054424e89cf038e3aca177c2ef14760bb2104c011028d00f626880150f7200f41f282090b7a093406e8beb14c50f9604480150f720f8c26883e107ca1a74207841f869604145fa838487d30fa421487cf06d2325201ec02109a218cc00a85c10f72034406b83e309a20d2c28f85510ab6155c240847f07de0b4c582841f0026177401e451f869600542e087b901a2035c1f184d107821a745e682d11c56050c00943e3802a0f8c3dc80d101ae14e420ac10500290fa625984b50fa50f8e28f85bb004213443dc83e3049a2efc5f5863287c71ee428f83e907c6005406880d70b72008426887d10c660d446838a2b178e0ce420a84ad1a3e175a20ac339027610523e8c7b9002a034401084d10c660d2c5158105067238b40eb47b982060052371c00d000e030a28fc02109a2147c31946138fbe32dc3bf4411824e104228fc015020a040c04b80d70a3e14e668f81ac8a3f0d2c00a8105070a0ce42ee810301ae2fac63284d10a3e04cc6948d071c363b24309451f88960d2c00a8105070a0ce42ee810301ae0d6404b8beb19da187424e80c30a3e031c04b8d1f1a660bb427d81e31aaa1b8a28fc015020a040c04b834b070a0ce42ee80c3093a112c0638359067633b430e813b0a3e0bb4178827303c6177c29c86e28ef312cc25a84b1101d1b8e65e87cf0bc708d41118946802b00842688633002a166c2dd85e317d6298c371472381923862379c35d19e51b8e11d824d0911105620a82f0802b008426880150c6515ce25a836919d5110e65b86da802b0054221802109a218cc00a85e318ca2f64379448981ea1bd2113c0c91b01005611385e309a22c141e08015034604dc09d8127091211e200ac2270bc60f045828bb308961c8c010861d09a2120423f841f0c6603d41a58beb070a319424e86e714c60d642448cbd129226f44d4801505f5122665c83ad16e9089e2f1877901122fac63284890b76164c66c821501ea089c40d8a3f0dc512263dc8572844f26244df822709111ee60d68127026e06ac39185e300b2022400983d319722fac3dc47798bc61de451f80f519651f1e16781848f1701641d74785840e13623bdc4b519311de62f187791a521dec4e7856d01821b7a3bdc3a3139e03d45db47798bc62d844e780f50ad91dae3ba845f12391d8e65c83ae85a70cf41698de48ae7178c4e786e301eb03d44c3426184c215ca11cc4ff04b6379a113c23912c6089c4a8476189e60eba3a4c34903651d1e67484d88e530ce419982ee8e4713342f1802109a207541b78632817f004400580be8bc70f9c2f143d987b225a2086c10d028d1bae1a882791afa09f236bc35f153d178e26886d7004218cc5b385e28a73170429c8de68bc71b5c26885e3004218cc39187290b7a33646948beb1bae1baa394c6d70bc61c8c26880210c6634a46eb8bc68daf1b5c01084d118ca18ca36bc0210bc634a43918dfb01ee031c30e86d70bc634a451f872885a3002c168812f1c351b8e5db83a30ad91b5e225849d0dae1b8c3814729818203dc394856d139d1ca64e783a3176d178e39180550bc602245b387288e5b35d40df47298bc602245f583511ba2352c56e85bd0dd731bc07b86ea8e4737d4044472189661362388c3430369181e70b86068df312342458449075d10461fb84108bc7134401086330696178c372c0f70e751b8e65b86dd8caa1a8424146d78dba1b5c1b48cbc8d5f05b46ee46138266270a133c26904ce25f22fdc517163a160a2f1c5e30c0d08e6112823913f514ce2f7890a8a5f1ed4053872888b7116c3b0845511f9116e22d844d0ec5149e383871105421ca2233c36b06da298a221c24d06962fac5648a62887f12cc675836706c6227a214c82d1c321f4a1cbc36511410bde495844d12490826010863283d712cc675413d89ee3312044c02109a218ca03fc3531abe35d417840218996165c09e80210112082403f83eb092a123c1e9810300da021403b85fb0202030c62781e314c6091c2de86e308861af203fc08903d601fc038807b0042132c2cb820907d604ec24a848f07a610a40cf861280ff132c2cb8021011208240f5813d00fe1344027808b028600bc1f58495091e10a4216847f0bc2177c615407f810e01fc1f583d307860e8c05e8aa7176e273a14fc1511bbd07ae044802103d604ec0d18a3f088211d4582825f8d8209320f5c13d00420224104825f0b2e132c1f583d1091e12540f583511a92078c14f8ad30b7a27f214fc1e30996001c0a185fb1746361c12480350aa2155c3bd842c83d7165c265820907d60f4c1e8848f092a022401083970b82160c2f081eb0a320bdc124805b053d0e5e2688597027a008410484cb07d61254060808904be0f4c1cb8b0508fe107c21f83ad0c360ce41998013007b050c0f48cbf00790e5e04485570aa2165c010820909960fac24a848f15760f441cb8a950f090e5e26580070bf61af427f86af103d) (ReplayFast.packedGroup 6 0x275c00c83c1160a26a417d898700aa0f9c35e89d508621632001c515179e25245ed89cf046a066c0328a95138e00641da801d13ae2c6c00180410c9a26f401b899880cb015402c80f5020606ac365403f848608fc4a489bd007e0f0458289a9152a271c00e82fb130e015418486bd13b210c434d403f8486252411f89bd008208744e78b49152a271a00cc515138e273c00c8243047e25244de83b5003a0194321864114be28e4538822913aa27642e6803f13a6141c1c98b1307fa17744cc4019979e2fc400c89bd00b62f24019810501ee273c4a48999032e06b45574019939e271c5e78949076a2fc44cc8041044a2d3c00c864109de28e41008a71130e0f9c4ea400580860254002481b9036074a5ebc2d518e52a760cf8a9c95e30f4c5784a9580762a5258dc01d076a2c6a5a4c3b516912c5e0058007030124260168bd68373131c58b40bb837202ea251c4a312112c5e0b68b1696c315646b44a71808229c2569c4c915a514361bd8b60884b129c21241e18a1a07820fcc51503f108e6691823898330ddc73e4c178a1e365a169c50f05a530462638acb0c2d175616b85d497ef0ccc6774bf586f60cfa5f9c4a918512f361b98e9695a3331c1448c6a93170dc456849859056262c1438984979711dc2754bc388d62ab25dfc40b08752ef62368daa97770d0c25281b29773114c67d4b0188da2c025dbc62719c52ece2608c7c9747036c4f744918fa2129c2484b9b998e389c63546598cb23032209c41316852e662fc859c96eb02c405c801296e301ec0f2824496c3166430d4a8d840a2a322edc5db0e092d4e0068007017910a609d8428968b055422a8dde963f036c5bd4b1d86f203640e74b0b8a22298256bc5a515ad130e1a784a917fa130c0df4b09899a2bae0ea8ddb1a252a6e2588a9a95a70fdc0b88448959717e47624abd893e342254ecdc500162f52261c4c30df22baa35bc4b5044d07ae31181ea8b17095c05880e318d1032e065858a8c2b16946a4459d898e18520f5c35f03d509c62cf859d09fd09b61368271067d19965ef85cb0cca1adc2f8407380fa01cc0094a71844a2c7a37cc09714e1019e1da80668ad3075419981c080c7095c67b8a56807f15a437c4017807e005c0314a9b8936135a103c4b5040e1352548c4cb07a216741f54687805e0efc1ce4037806e2f220fcc02d03f100663438018950300bc1cd421397720c4410948d390b615dc4694a598a522962538c03114692936015804b033a022a523c4f30bfd1dee1a1849f0ef606d2212c3ef08ca1092484c11b0361198e13e8279012e198a47fc33d066e0bb23b2c0b316e103f607e8013015a051222dc74b10620c9c41a445188b61142338c00b0ce1114647f890908a21d92521c37502ca2f7251fc0d9194928ce2f68a4a8d631ac462545d78c3e175a4fec36b17b9175e1b385d693f70db452b49e582a6142a4a7c22d046a253a4f0c36919e5270e70886a0937f037414c499f869e314a4cec08302091b5e31186d6932f0d2c1c346dd8dba0fe247dc4b311f5263605180fe931318dc4ed497d869a30621ecc9c707b2274a4b1c083020525461a78384928f036455d493b893e23ea233c4671c7d12e60ac84b885370dec14d492b8042186248fcec70d4123ee26a869507f1196e32d84d4918f0ffc4cd429b8b320a6a43bc37d1945209e04181ac90473384117481f82a21372358ca9b09a507e612181f88c930d3460d40cb8d621924065481b891606fa407c72914550a3e1bb828e8f0b131c24b450b896a0d843c240f185c203c2284c2cf06a231320efc37d1bf903c6285802703be1422031c0f100c519362028b9905c619323e9c34f18290ffe3e9899707fe26723e9c4030802272a3e8c4a709c91ee62b48e5f0af91d1e268862e8e5b2d9408946f98a7a13fa114c22915951ad66248c468bd3231c47c45dd85d617a2295c0450a55147628e84288bb715dc39c450987fe14242ed40fd805603f22ebc589153d130e261836f03a50e4e00e8507072511fe01383ff05c211fc5ef41df8d6a077a2c9c2e11405078601381e08b1f0ccc19a864f0d820c322aac4b50c3e136454d8d108aa3125424784248a9f3a7c638453989661d1a28fc00f1c6d13c62bb882488ff1ad427844678d2a135221fc15306c2377a214c4a708ca28ca211cc1f165233ca20fc34d18a510562a885c0881f04a46c243f9868e32ba1f4c0e31c410f9616c8e728037006c4db43e386d233c21cbc05918d908661a9872c842f12cc40c408987ce170200ac015011100f606d8102802b00f400a82190b76163c2c9859b07c600840828ac7015e02d46768cd906a2085c11d839707ca20ec1d18c491abe1db41ca8d0309fd0e5e66c82170476127430e8103018e0fa210cc02109a218cc00a803d0f72037406b840f043215446228beb04350866207801507c61ee401e85bd05a6035c20a8351070a0ce410c8bcd0a9e0e5c1a88c491a0608e21cbc3a30ed9086601e840f0b7a0d4400a87b9082a0e1419d8279067212745f580d701ba0b4c0638ced07c6008430e841f1892153c11c83f9084635942f6843f0eea206410c8cbd02a60e5a211c3f905d6044c0a88219102d107e1698bcc881f00543dc80dd018e33b401e835107c6008430e85c119b2127420a827317d60e143948c6f067208ec176842307d2))) (q (q (ReplayFast.packedGroup 6 0x103c41685c30aa203845748a6d00f610ac01a89808aa3131455183eb06660cec68a8550905b0f9c0e840e79182165c69a85f90be608e401b8abb01c2039c1138db7174e082c2348a6d0ebe06b46978e6104f51d7e2ab85c08bd30aac44844459952082a113c9db0e76134422288c10c660e8c6db8585105a089c75a8cbe844f17a461884830d3e333451884b5044e1d7a416cdb70b2e131412b850d06f617cc2fc8d5b0472315c0f3855714b1111646084d10c66165c01b84ad1576111469a4685893a20b42598c550d921a1426c482d912a0aac192882c912b0aac44a4a5984f62fbc2914989805e2dda1efc3df17cd1c4e36d8e3f0e2d1bc65f4827a8ddf0ccc5e2464b805e00e40d2463984ae2fd21dec3bd0de21bba1dec325063e1c4a01bc0370e750ea61aa81be872b273c4e3899914b2274216cc2d918e505c62638b4e806f05c42638355006e12ac09f83bd08d231ec09a8afb0c960e540e180b102c22c5457683a90c710ef601b84ab027e0d546948ad51981082e10583bd11bd00de0b880371312337c6db83a3186217a266fc98902e216762cb892b004216745cc83390be6315c11c8dcd0b7d30c622c8922931305c4268898910ee340424e817918231ff425a84d90d3e28c435b88a8931305c42688637086a385401b41798582262201bc17106aa05e460888c1006e127465f8db7186233345be80c90ebd333615587e8997f22a4241869f14621adc3fe4c31804224ac0998a650672105a608c1711182244c6db8c1104170ef41054c1189a2008434e89e693130aac45c48c189a226220bcc17109a20df443b891302f20ef430b85fd04171d7419388c082f3244c0b888771d5a0df42638355164e17f45c9820b02f22f4659d8316974f0df42bc857b159630442dc8d3496bb343c34f4a2796ea289a325c64b18f518e61aa8133082218e2511c48d17a1192e5ae8afa83d71cf40f58724862f0b3c18b40a1891e02820b0c16b02c118e65ba81c288df1dd419388d682ef18e43254171926e05c42378a23093a376469484b509a22e9c26b869f0d3a05da5d3c1c5089632fa511c49d06aa333426284b509a22e9c61884d714461a7a618c4c5038a112c68c8c30999b12ac56a813f198306fc1d6814494471a7468c446f893a05c46578355144613443198cc108de0e6c4e68cc592360e444914cc1995e071465fc17718631a7c17d4177898a346424683f7075a05da5d3c355091a0fdc51381bf0172052a3afc89f0632224a0b8c81712262e9c3af817119521d6c19088c08ebf244c6548ba7064e0c643af4ba7974e205a2ccc16b186100de12b84c706f616642868b270be617e46ad8c57006e08e20b0c161002532b60b08125034d05de00980b1144d05c60b88dd91bd22ba40bb8cad159a31f2378c3190de12e9e657881b99460ce40e8816701c237bc5288c728c7f12d431f86b68edf1dbc1fc88cc801f003c003814a8417078c1678ba711fe082c6e38d768927189c2cb8af90b8a39e42ad8392839f0c142e98e2281bf0de412b8355195e206c0e780df16ca124c0ea481b82ba049440d4cbb868e06d22bfc4f70afd32ce1a68e5c996311cc3e84caf86aa3a4a396c0b1091a1cb46f74ca78c5231e2650c4b51015325e1bd892a96532ca46534c958266069a649c1e3145131fe1e085c48c0b2fbc5508b6a8b43095c1bc84cf0a1a16642d0833f14ae174c182860498fb0f4c6f5418181ca1a0c0c04ad788f6273a410c29910c60814410477b8ef603cc75e48eb818e2b5a147c205051e031c63f427982a623aa100cc5704f1044e6ec8a4518ce04cc24680b116ca080419c81131bdd31be315819486030da451886c3060219fa5d5c2cf1755010666380410e2131b648f8d168083010450f4c598eca3a22625c3770bfa185a621c08101fd30ae04081a88caf112c74243dd87ba195a60ec3ef1d0517d61bb85f50c352fde1fa8d6497e317f428646178996185a5edca230666328a5e4cbf714452e3e04b81a51b3200a40094b6382661044633876502d601ac0d24b4f87be2c9a5a4c3710c521a2230bc6170c36165c31b417187ee05c40958b8e964b057c0b487649637034c5b14b1386de36920e7c37901be073a575c0d319412b4630e892c955f29bc55c4a95869e0dbc5754761809e1d8458c4a7795760f9c64b46818c120be43404a718c0627621ccc39b0732001c3b04a5f809e022a528c1251bdd28ee31884ea921312a41aa8a750df206fa340c6030bde27621eec68107b91c8632e86551bd91b2e25484e48d37028c4ce43cb8b8a0f2c0814695899636ba346c1e70aae093a326c92f0c87244c320c623126d09e612b833505aa09e46668a508bbb12ac537842c8b2b1a3422d458d94621b0c56844ef84da107634a8e66877b0ef418e832111890ef63ad83190ecd0e4e02a86bc80d308840344147806239b40a342fb89b212cc25a881884db127439041fd9a6a0ddc70e8670828b004c0a2814b01623a52022c285008a07f211fc23d121107de13681f68453011c59241bd837606f419982018916074a032c02119c50106083801f000900fe51886c31c62310c688403783ce1652012c193031e252a00eca6d14ed0066126802d048d000e001803f13ae00741758025083a0062012c3bd1475007654a8999138e0094001821d048608fc01f8949137a) (ReplayFast.packedGroup 6 0x1dcc40b861d086a0d6c478849d02a6081c384c45f0a4f0e8c48d446f91761274145846f0966136434f858d102d11be384835b105a1d1c14584d10c66206425a863f09b21a7c518838f03920a8415385270326062c0c788f308de222c4248a0d134a2584167822f010a2ce2293c0030a4d1c2624e870905161d1c40084d90d3e163448a482d893a0a2c3a38743096a136434f858d0eed1d1e3a3882d096a212c24e84d90d3e28c43ab8cff09a2312c44f484b893a1d1c41684b509b21a7c518877319fe21346db84b509b21a7c5188cff109a212c75e484d89a218dc21a88f09097165c32cc0c705121962416c28b102d1f3e15688108e8f134462587090e031274380470985161ff2380c4b509b21a7c51887670d670e3c46f453f8206275429f89bc85171344145864d0c3a338c2df43d585421c12145c28b07aa1cea145c28b01b62e4c359889f06421d62359ce99093a0a2c06d84d10c66264c14486d7126d19664c8828514c627da145c8a90cb2127426880db17263a64319891506ce2a7c4c98a63051627e2353c32110c915a612885688cb30f5439245f7989204022b4c349059219621eac00307aa21c415188a887ab000c75341d583aa229c15c884a83ab0abc151886e8143075419d80a10ad109861ea82608b5f0b0438082b510990b5e07a8dcf154d022e123824d005a022a11ac25705ad088e11a82228007000c39d45658bee39ea295c0c9130d148e46b86dd0f8914162e285c30a1e0e8c1d58560895b145c17a44998462211a19fc7c311aa23ec49b404987461572001c0030092024a16bc20f04020cfa024c04916ce000a100c2d70422080221eca6d03590fd620b89fc844b0afc15488b6817b063c4d7409f8a1e390a029c4c7164d0146157884280930e8c0018049017a027c30e834d01ee252472e805115ba089402989bc872b2cec38441e589ee15920bdc5af13a902f602480f5154e00a4027808c813f372468d809080a31274414863f0f9d01261d18003069a0e141b783590c3a131402880c70e8e02f40248dd101da15ec04f83ab04720fd424b84990d65011e4d489bd138e27444ea89cf008e1a9a05ec003069a0e141b7889700a303d40f2807100060d341c2833b02f601441b5833909a202f459e846918e6004c63e843d18d102f607a81e500e2000c1a68385067605ec3a38051098a0dac53181a70a0a0e7405e8a6d07a60fac2dd852b139d02f6001834d070a0dac531850509a2131455383ab04720fd405e8cad16e90796001834d070a03d43a3836b009e20b20bdc1e51b850146001834d070a0dac1b7821d0e8e148c6a08e8d00a205ec2568add0af616f41ce80f70882111c0ce83948a47000c1a683850672260407a819d189a000c3a3834d070a0dac4c08953098a05841e980f517aa0cec6348c7d06de0dc430e84d10a460fbc24e89cd0966136434f8d19102d273640c863f11790e561ca89d88a472fbc2c2852293030e141b5836f156203d23a3c003069a0e141b88746905b022c0f2802904f616f4531882c91ff23fc52740e794c6039a21ec43d0872298c5b880bc8a4732e44c085b90b76079c2914981898a32e405e83f51a45254e5318b70918f05cc5eb48c194c20bca073c0e70a6e0932073c24d01ce091244bccdb01ed22560148a5e895b2b3433140bd895a2d2c05e427d9c9609f2416c1e5048d08ae4e8822b13791dee0c1893f0332252a3afc4f31761101646389e3080a2722295c9d1138e26f429589868d0b1a1450785af14291a162d685b11421199e603827a8cb72d4c6e74625896a196c35b42238446254a2fcc3ad15b914162ab8e7e8007000c28286250c3a13443268a650c3217cc2fc833b18ae08e40f78a288c4b000c30e84d10c9a10d448988f106322352233c49f08b2119a311c3b9076625522f4c45f040d16fe22289128aa315443128623126915b62cf8b988a0b14144894551922a187c48845058006111631289308007000c4ed442b8b520b74132821d03c6156c16289bb13d219dc2828d3c83c3131c63c402183c22732001c4d10c66000c26880210c6d078633381e0884f016458a43bd89a23402113c2c1126108562fe83128407131c5f841eb893e1dea073c5150ab900de268801c80070e8c001872501ce134411380371181039e00180e7044e23043fe84b50896127426c8c110d3e307410a8916800713444608227000600de4ed89cf0c6611a46db820a80071344001801d8c66276a001c22703d600dc4608db70b2e039c1de80030be617e41014003842a112c2b6849d0d2a0ccc19d80030d2a0cec19984c5162a05ac6db859707de0fac73c83d302c200742138035150609da0f5c8c1042a12740f542159b6e165c26282570a1a0dec2f985f91ab6080e11c8c570ebd07ae01b88c11b6e082c2cb860901ce089c2f489d503d617cc2fc823918ae1d7c4e98215137a225c192831904063af20f5cdb70b2e112c2628b150d2a07ac199833b0007031c6eb827715063af400189c713a20ecc40141eb82d60fbc26283eb1cf20f4c0b0801d084e00bc01a86de81cf244c2a880e7044e0fbc24e844508d22bf421585ed03d5154639d844b0857039c11383ef11821344319844515fa0eac1d6842b172617dc07083e70472315c53685bf1be23902215c3ad07560fbc57e85ed14e61a146d886010ba6)) (q (ReplayFast.packedGroup 6 0x2d14494425d9386120a10bc0a90c5225ba011c1e9049d00760118a670039047e36c8c1f0df5045e2688e64804301bc0814005823e045c002401d8ee6007430e8023032a1344010864d0039082614589368043378400ec817003a0084001849d004612d410484d90d3e28c41c7825d051a085c15c826e851b12d41c7802306f6080c3808327056a24ac429425d84120074011825d0572008c0108003003a12d424e84d90d3e28c41c7826f9cae219212ec4c7194e085e24e84b509b2395c41d420980421cea00ec49d05f6007440b40f386e62b1200ec4d1003a03cc0108937069e008c1b6869f14621b0c00184d11c62344473481510bda0974104869d1446355a104c36d1cd209741a780030956355a079c49d05f6008400186a10caa184c34f8a310042000c06084b50412085c1ae81cb09a218cc4b980f30e75085e01082090d4219540018b9e841324dc010800300460db434f8e690d8628c45cd828d11f61cea010c02309a215bc010861d041207844254209804215bc3214021902e12d468b8021096a1a7c518838f11e1008601087c0808b0ac44174021804615bc0108044831708145c08c00808b1a7c2688637086a391449b40218042008c02282031d550116011856f00423aac2688633126e0c9c46a8bab0a09008625a856f0046008410180450d3e28c43594045896a127426b845f074623e2010c0210ade008c48a849d09a218cc1b485a901de13440228d291d6232f44f38209018e12042c383ca808b0a0c10587e905f2087410282c7138a19d451c804503fe14c46104173856e1e42010c56f004600840b9861d032a15420b9c56f0316085c137842b02e6120a137c2c50f81085e0c580210ade008c2868e57042e1a8432a877d04de19de15b87de8a1b008c72b850c8c6b1e3c15b87a28a1b008c1b9818b0ade1344010849d0c6a1f0434f86a114621b0c32a850d059e1a8432a869f0b0227b4601888d196e18a2286c7e90ed608145cd418b804614340c58816842f085c68b418b989e12d424e87c10d3e28c41c788f50d3e28c46638c8f03151436011856f0d061fa412b8bcc804313442b78023004218740f0864c88571a8432a86128043008401180dd098a3174080810307a61c22010c023189e22b42b7802083171a7c3508a311a1e1954718818b03621eb2010c02301de1344319820b0a0a095c61a8021192618cc2bc84c715961432162c4b50d3e1d6451887b319fe1eb2010c2dd043a16a4141826504ae078c1a8842b058a324c4dd8d15004219da456c02301ba166c0818101074632441d687a98052023a3b5c76b0f6a0c9c3d4489f81ba39323f4c45b06522bd22b7c02306da25442b7461f86da25422b7c8170fd2008c2b7861e90771a7c518838f11dd1d6634f86a1146219541c78cb710c9187e30e828b126e10d430f861d18c115be2b78759126d14162cd85049007307c65b88588adf0da424e856e8fd3205c3e180230fd2200c25a882b98da2222401c023189e24da3f4c4b506da12743e0869f0d4228c43618e690caa0e3c7188d1104ae307c65b81510bda21644fe88648f8312d468b476b983e32dc42e4759898e329a3a1c10102061c2601480c28c5315dc3e0461f91aa0c744784609896a23cc3e285d9071d0a2e30f89308047008c6f0828a868b0d9c1a2459f8152029c3ca456f8c121874384833f040e265c0a988f0804722ec011853f8e760a8c00188888a472b840dd442789061a8432a844282e70e8c0b940a5893a222405287c284d702a41354053893a142a011c3a313b6008c24e828b0c52014c3b584b309b21a7c2138ced02e5109e3b58aa908963072029c0530516109c2918ced0fd1148e145802300a6109c314852319da2062291c49d06ce08242c3859e884f1274213850b8eb210fc44f4427893a08fe1b2819984c603f632c8587018e14fa029c28b004618a424e8ca900a6112c55488ad0ed60fbc2598367153e13642c3869f01fa05ce401845f0e8503f65188cc71a3236a441540538516267c1458ca900a62fac3a240538516120c34f836b004618a45f58385066a300c29187748047276c2b780230ac620ec5ec822a80470a2c676856f15520fbc456844b09a218bc263849d00a618442248151004603f422f87430a161d7207ec8030a162392011c4d10c5e131c2258aa9051622b40298611084e0fbc1f3844906e20e040b989611456040408180fd047e09044cc89b713a20664011496186e228b2029c62f00a6167e53189808adf0a2c268862f0b3e15bc4e7848109560f7a2b7c34f06e2131c029861b139e120469484810956302456a8adb1c3e0b6c2b7453f850a14fa2cfc4d10c5e0a2c4b08893139e26442cf81c707ce18442c38371130e0e141428335062214fa4c8c371098e014c1d68a7b1303275414389bc92c30a2c26886b90c5d1d163a286dd8fe21b743c049538aee1f82449c7590f3e1b74449456f87a615ba3bec7dd196e1df247dc0c1154d229e0058c588b5f04c452841f78a3607da0eac1d501de16ba44bc62d185921362268a9a8b2b0e042ca468188621a02425c5bf125d20b600189288ec30efc3b0480184ae30023a3c373151908ce1218bce804708cc0114657896a1b1c32e86a11a2231ac7188cc709ae17b42c38151018e195a237c7ff087e2382145c8bb08de0a2c26889130c9a) (ReplayFast.packedGroup 6 0x17b425888df0ffa349c32f863d086d039624e87b10ff2237425a815306c20e3c2f4865d11ee195465b886d01ca0084452859714ca2b644d68287134d09c60ef80650a6a082a0abc15702aa1fca0efc0651c9e00da032c065006e007430e84d10c9a24a422a81df125a1344326836f0c3a0e2419f41df92521154268864d11121de440b815503be0a2c44489290ef2077c268864d0c3a235418e868906d623c20efc81709a2193430e81df069609c41c3860884e327842ec87c283bf115424e81df0f8a24ec46b41df86d21f0c21188d480cb019401b861d09a239643264065803a00dc268864d03be1f0c30f88171252055422a806483bf205c494815508aa13443268779093a081c49d836506d21202032c49d11760d941034053855a0aac39c403780a60e0401b81df1d32134413880650c6e06540ea406580a600dc0ef8065080d09c6029803703be3a64111ca6b042f07bc45d41df80a612740ef83ca83ab075438541fd8fce0adc3ea41ef85561cea0efc4550962135c34f8a310de6205a0ebc2ad0f25047e1508794815322ec02bc2ad1261014e489803700ae133c00e84d10796115408f8053006e14d405483cb096203bc06085811112326c10b41cf857221c2054c913006e015c53580a8823f2a5456b40a9917600dc29a8053055e24c202bc0531226047c24e801d1252115425884d50d4218ec34f869100ae00dc0e7881312a60abc3f58a990bda1f8405483db090e10ca0e7c49d08aa12c426a869f0d2228c46968155027e07b454c413f91720ae4428405780ae0d3401b801d027e05d612b86390b4a2a640e789fa827f1274077882d08aa12c426a869f1462205c077882d08aa34b44cf850a80af00dc077882d00ae319424e84550962135435086550d3e28c440b8d2d168a1e841978cdc80af03bc24e882d08aa12c426a869f14621b746968c2f11d6224a029c03700a6088c0298057003a00dc4868455027e1a740f7413f893a11ba029c05700a609c401b82f108aa0074268813f0a6a34a42c0847b13be33b42ed413f806e0bc422a801d084e133c1a58371128e2aec5918ddb019a05d458b81411a6e0a4409f4175957603340ef85811646251c267834b059e34ac0ba81d71a6e0a4471a81fd09ea15c41ec8a9314c10bc600e8ced0e6509c602b80530796115401b801d09a209c429a858105e2204c4a98d2908f6277a178c27108aa0074268815505150a3e1b8828f18290a2e694847b13562fac0bf4271893a115425884d7025f1a8432a8889196e1f0a08fc535006d015e029803700ae047c09782239d321c9a0f7c4d11a02128a097c49d025e014c02b811f006e12c422a84d70d3e1a441fc87fd153205540f6c5ed086d04be02980570b46047e01b801d09a2047c2678535152a16043b6847b13be3a642ed411f869e00dc5a4858107962b245a4849d023e274c2bb89530516214208fc49d10260a2c45d405780a6127400e80570e6612c422a84d70d421954221811e80af00dc74c8053093a007402b84550962135c350865510061f0a02bc49d101a12d468b86a10caa200c3de4053825e014c0f68727006e07bc1be801d0446095c06c80571705088e0f780371742007413884d10c6e339c06284f91a8614ec27f857d01b617342e98b8310460d4441b82f1127a088a138c03700ca07be01b801d189e07ba072c37b01ca095c1a8829b187a033c6248cc3028107be24e83f9093a120a0f6c6b9006d04fe27c8d3480a704bc01b801d00a607b409f81ef0e360c7438a41ef83de313c251413f83da1ccc46e81ef0ff20d8409f41ef816e0d545918c09162e148a09fc8dd093a13443fc843f02a617a4228813f11ed07b6309890a80a72d9c01b805302870dc44a84053803a04bc0a183ed003a050c0298ced08aa1d12029c49d08aa0a2c02941438e66117c676880c825f15bc341856f003a19d4097890b0e4a12742a883f8825f19d42b7801d12161c9c01b869d093a115425884d70d421a7c1a884d1094634ac0a18259025e1ecc347865507ae2412097c2cf025e0bd467e85df0bc209c20a1c1e303d904be0a1812f02ea2c6c5c141ed86a234ac12c8377059e362c0f781ed1a6205d469a8bd117051a761bb892a8ceb2fac2b745a3803a24322b7c56f122600dc1bb89508adf15bc309803706ee294a2b7c01d0b4615ba314c99f1225128e24e83f98ffa0a2c45443ed893a12c422a84d70d42195438c83f90db50f5e1f684a302360f5a309c49d0962115426b86a10caa23141fc87b28b470b1c399456f8ade328468b456f8d4219543b787ba881321a415088a085db0b3c0f182ed081208ba2a8c0b706aa37640dd8aeb02562b3469545338bde2192286c33d066e0bc2282c5ef0e3d131e2f788f0880f0c9c46a413f895602dc1aa813e84df29fc0a54037806e09bc49b43d787ae101a137c4c704de00741b78929069e11542688b0915ad09be00e826e884f109c38244c7879612cc22a849d09a61a7c36184b711e20f2c5f58455067f127419f44838ff2279446e418186de254202bc0570301120646c8c65117d117e24e89e511d910d6722869e885714cc46f41c381b2168c58e413f827e070c096842b14de2b34623442b81ae01bc07f402181ae00821e5c01d12510b1e676890a858b33b43d9428d99da2452145c365168909be40b849d06d2))))) (q (q (q (ReplayFast.packedGroup 6 0x321c52241e9893a07c40f4888907020bdc44481e9082e24a424381f1086a0d7417d813305360ad438f42f783e20d7424384170a7e31940f4813309a20bdc3198ddf13ce054423c8087034510d61ae81591bbe0e0615a87ca83e314fc63282fb03d224a425a81f109ae1a7c51886911a4e325c0f885731756111448341e9893a0bec29f8487111217a41c0844b056a1f942ad8b61010e07a46a74381911217a425a84d7056a121c29f860f070215c438f8b5d0e7907a60f48e6285f7184c20b8a67090e10d417d82f7095a163449442f785ee299c29f89291756163217dc43505ee112c243841714ce2d8c29f8bab0bd2127417d88ef0a770b0438e42fb96ba0bea17bc44b090e105c099853b05ee2d8c26d853e886b121c20b888918ca244c3208d8d096a135c21a84b509ae2d7415b88ee8c830adc499463b996e0adc32a88150d422af2307c3730c1d18e634f8b5d1c8a1e4220bc63911110a6e1678ddf197a05440638bd305360cdc20b46398b461f0c311c4b518d9184e63285708c1f08143574445859e1d1c2228c0e8887110c3dd4609896a326a2f0c5e1110517de68e89128a7f14fc2f4cc6512251786226887c8bbf24a40a889b28a7f35bc29f45cd889a248a2d1ca67102d14fe29f86f68b3b0aec15a87828ae7236c471849b085615ca2cac8df129a245229fc2bb0a7d163617b87c9089a2534473457189a2325c680456f856a1b6a052c0a50e750ba60cf8b2285cf0ba4173453f85621c0a228c71f1936219a222c15114650cf671e86a081670edc4e4402380ee008a02bc33d0ee900564948057003a22ec0668445102e11440498015003a2fac049861d1bfe02cc4448251126e1f0c65b83490ca60c0447844518a7e22ea056c2a311110056208801500ea01ac056444580ae1ae41c4c4d11bc50a2e03a838883db1be40d5405780ae24a2056c44508a1015e02b88bb09a2244c056864d0542167444440ad8aa2244c45d8057015a15bc2ce87c3126e0a2c15381ed1776096e12d88468adf0a8444440ad803a1044056849d0c7e1cea2a8c0cd102d14ee49284591239148e1818be080af22ec02b89128a17142c45d40b3882202b60998c67016602b43b2816100d6068a285c7cf0ff913fe27f82ad05421f7227fc7fb054a1f6a103c159040d12b616783530266319c592843e842f1e3415b879c819b085c06688911bea22a2251cdf7090322d430189d9117a17bc44e40cd91aa03341be8a2b042e244a089c2a3055e221a066c217090e044c6768915019a3a842404113890e085c6fa811289071a0438e41138e4a245408984d106ce120c00184ad0c9a128a256c5ed148610aa251c49f0a71120e268864d022612cc64d8870822737d40894443889a1eda089c7b3122a044c0998d21091628f422184818c0610ac4ec444386a6328c40d83391b3609fa10bc443042e2242062c3570189058e06d84cd19de2c7c199815d02c61d9445380a11bdd085e10b84810886036c58f8e9d02ba058c2fb82a1054e2072240c443006e1d6a221c483042e110c24080cd116a22743408e991179110e00e844302ce01d409b81a2819b0dd41678ca502ca339457580cc83af0a840eb44838906085c1c78487806e1dca241c2170906036c1508e9d054e2092241c2a1006e1d3a240c0370ead11ee0148aee852317bc25b8693149503161be80c519ce2aec1488b22887b11a421e43db990604d41ed44758c3a0ddc30c884a88df057c72d430788be255a148c291060d117e31181de8323266c4ca8191127d115602c817c80df01e4037801288a30964009421384260c3220ac1a70346020c23c420d89fe374c10640898ab6022211cc2391a461052222c411075a3122221c1d108222c6a21fc1a3010238ba219c59b137d033e0678caa82530b540948c3a884f11a460e4423851638fa0c5c36914621b0c6638e31018e0544648860f031503ee57b81f301f50fe6041847503590f2e04081aa83170dcc0c5438f879601d41c740cd819a020409381a281b3095c06c43ed81f6096406b801287b72c940d143d781ba258a1e5ccef163e0cec0ae81630d6a2d921c7cb1f01b605740b18c4901f5096e0518115067d070e12d8d9e81b32c7451f837901b205740b181c31892310a06ac2050a960354400438980d6004a06ac0d5019e2dc40094127824e322219fc1e311fd096612c8c46867b17bc3ae432f8c4e2d04620859714ca39e42e280d706110c7606b8c8c85eb170c56185c485e30c7c3ae428b8b1a194a143ccb71c8a194a095c3531a4204ac3b281c084e30b3c17a41ed894a1c420efc9ff140e0ed44ac41578b2a1d9a0a9c667067a12b2097c3550c7103965ba8a7480cb02fc719817c806f00dc03280e5088901fe018807e81cb00dc032861d003a1904671861d0c8224a422a84b1102e1bcc0aa865f0c7a07b4532406581ca01942df803681cb039401b8ad101ca00dc24e801d02a624a42588455025e13520a9c61d1cb10396072801d006e24a440b815508aa187424e820706ca065445d40e580ca082401b4065806e18740328ce300ca00dc30e8195003a03940a9892908aa12743fe873b0c4a22a20a9c53500c9039600e803700ca03940ab8455169218743fe81550c3229941bb815282af2d2448540e580ca00dc30e801d03be05fc1388dff01ca11540ab8a6502a7) (q (ReplayFast.packedGroup 6 0x5444268287126616941bd80cf1086020407f8cc903510a1e32b828711d101161a184b50266011468b42c9858e03ac3e042c7826618d20d9c1b3000a06d2022c69f0d4228c432a84dd0366054408a8c2b008a215c15e881c808b0adc02240eb8d3e28c407584dc858b1fb415b87d683fb13fc0fe429f806604cc22585d1053e0b143fe84b509ae1a8432a8cb710d638fc42a42c58f660a7e2e8844b039212d41ae84d71bbe1a840a88655053e0c6419282c5058e047e08f879e858f1ebc6b88788858b38fc65b887c853f112c2e884b502ca075c099885a83af247c26b41c98066205a0b9c0330efd04e61ae8ddf01d7054418c832503ae03ac6b8817311dd03ae14f8782815b2d540a64033806603ac58980ad039204e403e81ac839329dc05240ad81d6029405685350066347406082e901ee0b12075c0a506fa133c0198133058e1a540758bdb095628f455d8ddb190636945108d4301c200d457685dd092a2ad2075c0a506fa0b1c34a813306ae2aec075837d19460df45918d7902ba0722163c0ad14ce0752162c5810bb6274a10bca891449072627c82db1be5029601980a5125211a40b383ad03a2038453681a6814b00cc0528d1d0392299c6fb82c5019907260e48217014a00cc68e8df70862180c2688633056a10ac50e41c9814a02b40198d1d1bee072439383190e39085e44580a50066085c68e82b512290b16438828d8632219210bc0ad0e7902960528217096202b4099828d10b213bc381428d893e04cc383885d04a3107426c4217896231b4052c0ad0f8a085c05286c6842f12dc6fb87ac837b114c395416582661e92056ce99015a3a6c47840ad9d4202b41638ea102660c6446640ad815a05941b184b70d8e06f453380cd05920d1c1988ced1152094443841bd815a00cc5e482c482cb0a34056ca6706320332019c92300662c8c0a8837d10ee299c10b89291176059429a80ad0e0a0a9439c416589a2185c2f68a4b0c7a1a8c42640339246059409984d1126e299c06683d51252346c0b385850c66206c09881bd00660b921fac00b02622e3c0de43d59bee1134259849b09a61a7c36184b711e1085e0b18165842e0f540b28d1b120505960b282170e5e24a43db887d0962326a10bc2171a36244c1eac16514ce0a44168c2ab11750a461ea870c842f04cc10b8291125212c4226884d193e1a8432a8e3f10b10a463cb8a67042e0a8c3d0421782ca1ccc42686a10caa04cc38941659d323a6c533816519da3a84066821710f222bc15088fc842f0a4410b890685230c6443082a11131059624d8a67019a0b4471f86530caa1b0c3508291109a033424d840907ea28f40b28325095e135c2258459082910260b381d11952033418c84090966315468485ed08962b4c0d58075163510561e581ab010620e21fac31911360a8443142d199da299c7508e9b05a21eea1c0c3190f59085e5338e9b1146236c10b8dca852333b409982910702299c6778ea11d360d6443688a50ad223721c0c0cd1a1a230a148c4b1089a24540e48e9b163e0544148885f05ef327460642d1963e05443e282910f221e6c15087aa842f21ac1a288da83af075c10b41e98bde1eb20e4ca67019904ee0ac8290826704cc16e81c90aa104ce0e4813311762224150891282670b740e488bb06ca121c099813b002a10c4066834b03d2112c24e82f703e2069c040806b05a21f1c71742f782660b7424381c9002a22ec68e82f70f8610d439d42f7893a18fc38141e9893a121c1a58133039222ec1b2813b1bbe05440f4843f06720e120f4c1c911761c8c39d413385ba0724066881705ba072400a848707ea173417b813305ba072445d836503d200542438ddf02b21f0c25688e105422192099c1e905ba072400a8431090e0bdc1c0844b0886114c2268133104e24621c0c2f705ba121c1fa81c911760d940f48015086213446ef815102b210540998beb0f590bde16e848707ea072400a88bb07020bda1facd8d0ba10e0621885e105461f2a17bc2dd090e072445d836503d2005421884d10e46377c36d8151026632540f883c308f107a616e81c9019a205c16e81c9002a173444482dd039222ec1b281e9093e0054218848709a233ec6ef86a102a219543a48115082907a616e81c9002a12c421880cd05ee1f240f4841685ef127c16e81c9002a10c445d836505ee0b3c1c084350f9633ec6ef86a102a219543a482a1022a1c941a583f4886b2ca46964381893e10d217bc365093e0e0417b4435886217843918702882f0b740e480cd0fbd0e061c086090e390e0624f843109a205646ef860917810bde1b284310bc21c8c6ef81590df907260e485a283d3327c37341c98392121c0f48cf50f85072644485e9039207a417d848701020e0422582f68703127c25a84d716fa1a8406383618caa263438842fb8562211a17bc2f702a2176426e42f7810232d214fc2b705621e1a147c90d02b22382052c655014907260f481c9051e222414dc2b50e750a3e2fb8486839312d468b84870a7e12d40f4813b0d3e28c40e4835d09ba072c0a881a7018e11a46b889291a4e0a6a0e4c69f146214fc25a81c917560a3c632891683931a7c5188487096a07a409d829b06c2349c2ef81c8853711443d7428f8ae20d2c14741e994ce07a440b41f1835a068c225829e83d3121c20b81e905f6) (ReplayFast.packedGroup 6 0x106002804301fa134473284b3000a010c14180b7093e03bc26c869f0d4228c432a80451b1e343c718849f0082237a022c00501b2205a021c04301fa0e22021c93701fa02dc24f8045008622a42eb89108087010c285404581fa001409a815d1d360664156804483333a84240415d896602dc24f88a91222057435840fd81fa246a0aecea10d5903f600281b3000a0e3c05b849f02ba107c07e88bb033208fc40c419991760d9c0cc87ef0fee1a0400a40fd800a107c1c780b7093e03f440c823f117903f6002838f102e0da425980b7093e119c13184d901fa1a7c458842709010576002838f016e24dc40b8913008722ec24f80428273031c09c83b11309034e55d8b2301a605746248c8483932aac1f241b384ae166c06e8c811d3a05ce1b98e24816f1f0c00280b706aa06ec0928caf0a9a0fb20b2c1610891056e218842a8277083c100401585ba0052057c0af04b100de0c3803682730a0c32c413581b20332002c005111104a613389b68067112c22f40058392188c00280331a3a1f0a039c073146e004a019c0331111041e09c8ac88067248c01983a3000a04d40e481071252113424d8723025104d60e484b5020e326c3e140339236041c019849b08b20724312800502530d3c56488ba824307642a389b8820f041c39d4033827600cc24d825d02e604a40b24033820e00cc09986db06921b9c38b849b0242056a083c135089605dc09a81b3089604cc0838081190a3a740dcc1ed0359041e48c88c90896041c41e81d9136d06ce09a844b08b2246c0bbc08312c604140afc08303da209a09dc459123504e619b813a826b001409a837112a200cc09988d50252205a09ac0cf039212d40028139133e0d3c09a893711e2248c56488bb068a1a841c6852682b712d419e84d6827300cc40b81290066205c0998138827703746094135800a056c0e481351692267c4948923126e04ec4784135826a07220adc00502b6050c2688de30009056e019813302b6057c09ac1350f85057e6678781093a0bdc403415b8fe204e63d38135896a12740eb4129896a17443e18923193a38fa002c0051225048e28b85e4823f04d41fc410795e607cc5ff845e800b2224002829a819705b40d54005800a04cc0e488d5093a0bec0658081063206ac478844b16fa031c1508d711175032e0b68095863223c2002c095000a04cc15a873b11aa0c6447880cb026a2ae43b2806b07b50256494849d0392025408f85cd020e0ac41508081105102562e6835d16fa377c06382b50562054404a411f823e113422983d71231047e15881070102211a083c35d09a22df46ef80c702a2258c23c81aa812b04cc38b86f506321c746b88290800b0014489401f893a18fa002c005012a047c0f581070e05001608f8107012a127c25a8005018e0d740e58a310cba195450f811503e207ac09982a105621c6437b801f063201ec38f870f01962d3208fc033020e0254060811f0dc2029c4b4411f8066041c15a86e8820f001406e888901d70a8445d40cb82be04a204ac0950ade1e5204ac00501ba047a002c0330266001404a80cb093e03ac3ed86ff10aa12d412840eb8066001404a80cb0ffe12d464d872481971ecc04ac0330266032c24f809503d609ac38886550d420aac15a87d70faa13bc18c84d90fc61f642588e571251025607584b50196127c002809509b103ae01980050dcd032e01980050266030406580eb020e048c2cb82b50f1e127431f878d0b3a32441c04123800a00cc06580c101d60ad43cc849d0c7e09b431c878c820f0ad4160879281d709ac4b440cb800a1b6a04ac49f0d42195410b8710803f194c71f8730800b244c00f84b51056001408f40439d7a0a2436b401f800a00cc7614005800a258c219859b0e8600341e985450ec5001600f84b5000a3b3468b401f80661ff4002c01f110e001400f82a1116d007e08380058086001400f8887026623440228cb7064a194c4218a31103e35c2022c31911dd007e3df80058086001402283fd030e025424f801f056e032c07588831cae0a32075c0cb056e112c4458319093e0d7425a84d9153e0af434f8587183a2082065c2b708a621d4041849f096a345c1b086a0803f12d468b8ebd0d3e1a845188655003e137204ac4b502660adc3c780eb1a2d010e01980431021001600280cb020e127425a809509ae1a8432a8cb7110d041e15b82ad109d032e01981fc800b011424e8004812b04e41634005812a12d426b86a10caa0d746ef8b7d05060ff40778187003e04e450f80050e2102560198133058a05cc02187dd0c7632dc32a86a1063233ec3fa81b91011010e0198676803f010c0998635143e1c4400f8107024602540bb40459226072402288890f86033c49183430b520d7425a80ef030e38fc329865514621a8415082b109ba072c18c884d019622ec0ad8849113e23ca0adc929040623c2067c13311a9032e36180430c1a182c29680cb0cfe033c18082cd0ca1032e12982550195033e180867f0596056a022c1c9096a0a7c2e882c9008a033c0d9887b1c7e1954350884d071a22041d1887283670d0c25a80ef1a2e1a7c3508ebd055a28c432a81b309b9033e14f81c9056e24842e882c9008a12d471f86550d420a8426b884d08b2033c45583a31165033e16485d1008a0ac471f865506321a843298a3109ba))) (q (ReplayFast.packedGroup 6 0x2534477853b0b2900de00e80a9000a1a0c099400380061e0406c80a9000a04cc243801d0006007c4a686830f5d001646a80a9008a02a400280d909de1cea002c7c3000700dc3b981350006045c052801d0152001406f801f093a03841af80a9027614e2070c0e1003a02a400280df04ae0d5407987f081c3029400e80a9000a037c24e83190fee0074070812e827717bc3fb412f86be007405482c1153e161c15d8e770f990296052801d0152001406f801f025e04c634087f6825f02a400280e10039029600e80a9000a037c05287fe822f000c00e80a9000a037c0ac4003826a127400180d9003e02a44a688f0800702a4002801d01c2007c06c80a9129a23c400180d9003a0dcc054800504ae1b5c53e8ebc8007007c06c80a9129a03bc0028003003a18a4477855507c610aa070c35501c1033612b8373151e164406640e18b16166c06640d9819e24da066c373046a295a052c0a9000a033c08b40a1841e28ba00fc0a9000a0054416401d806e028400f80cf015203640668ced105a0074052875481b3028421887570142038400f40cd8142007c06680ef105a0362066c1310199038606784a281b3033c05480a50e9a0ad43a940cd814202a40ae86cc814300dc070812f01b2028400f80cd015213bc39f40e181c202a4002801f1a3604bc06c80a1019a37dc077882d019e02a430189d909de07a2097c0e1003e33b436980e1003e33b405080a9000a37dc241882c81c304d406c82ab01de007c09780cc81b3007c09d8772814300dc05082ab0152011406c40a1803e033405080e1093a02a40678045003a1d0436a815b04a103860548045000a20b4258801f019a038400f80a919660012070c0a9019e01143da852f093e326465d40a18152011400f80e10142033c15586d481c3133406780a902be0dbc6fc81d301c21ddc5b28caf0009057e067891682b3033c40c40d98e7a033e06780d90152057c099848706a2005400181590b4203320acc15f019e325c00f4139815204cc41684870e3a05646ef81bd063e35cc37a401f917604d440b80a9003d04d60548135090d033e09c80cf077904e609880370271057e06c88d482730364066881701b204e445d815f105a05d424e816282eb22ec0af882d0d3e28c4696873a82bf02a4099800505561b3a0a1c6e90582204a09dc0a901430284002412f803a24a4258849d01521ecc1288724803b02a400e80030009036601b80d90ee602a400a8139044604e405480150e76205c18c88f106ee02a415588bb03d61f0c09782c1126216942c5813b14ad04e648980cf81520114067813900060d340ba40cf828602a40674143806e050c3b9849d0152001441681630d421cec0af87c282c712c405484d882bf1954733415d905a001209cc037027232cc06c41398ee622ec24e80a9027218fc40b4139815204d600a873a826302a402240d9815200143b940a981b204e40988817015203666f085be815304e430e819502ba22ec054873b0d6e28c434f882d01b22354243849d026a246c6b980a91bc21cec15582a91069057606c8de111aa15c445d80a91bc21cec15182ab10e104c606c861d1b220332050c131024a16bc050800d16e904c66578da506720d540dd872d037d02862668131024a16bc57480a082b712c42598770829f074440d816707e9036606c81399bc2190a09ac4b108a6135208fc5050e7903f6025817c81b30364268884b0c3a065430e80a90e7622ec151838b1111036629a861d19c602a439d861d09a2205c30c819514ca11d41ac88bb0bda025407e80d900060a8c43840d992521ab406c862481fb134423a861d012a237c18d88350ab636e206cc485051e053a054cde109a21934268884b12261874054892903c222ec2cb8a650ada17cc150888918ae170a054cde10b7e378405440d391e21a0449b40c782b62452054c4d101521932062c6c1086502a6243861d032a02a43e180c70686127430e84d11176031440b82a1111211d447883191a4e235432e8655177606d4153825a818b031406982a7108d031e30e8195086218742688e05102e11d42cb8a6511be17b40ac8d270cbe18f406386ad0106384c5ec85e31069031e2588436818b033416e80c4815302a4104861d175a16fc054c61d09a202a4049864c8153121c5a480a91176187426880c706b6036448d811f1246113407e881708ea299447885ed097103f60668d790129036605488bb06b61274268845308ea058c4788207102d031e5a48912815318740ca80a8816f10cc06e89630d8102a630e87d30c85011600a8486807f2f6401f40418baa306200ac01507ae0102021c55b1c91010600a80b7093e010445d836512c626740638cbd0896057a020c005071e205a00ac91b008200146278041000a00541b88a52802b244c0548041016e001402182dd002a04d45dc869f1462205c693869d11e1010e02080b7093e011445480430ffa0d942cb813904c5011646a8041008a03646db809481b3010406c84531251036605b8005093e2df42658597018e0c9418c8a91108e23c4040868d0bea0832022c005008a04d43f740458082011474c83190fed01166bc881680873a64020c0fd000a13440218e650082001402180d901fa02dc24f89151266206425a84d9057a1a84424865501aa1c4450f88f30146045418c833f11ad) (q (ReplayFast.packedGroup 6 0x5e445482af122109f65338cb30227044c09f4277906617bc42441cd9252180c4ec80c7056a0732138ce6f029909b6360831284d739e457c426785c22352131c2bb108d0976342893084b713ac00242598676391c377425587fe1012055c0c10155094e4e38237139d05764b2896b12da05744b34251876a246a11fc3b7123508de1d9891a846b115c48d422d889e246a110c3b9123500061108000836b11b40da40419a6201020bacbef02e9089e0c387e8844703e423d40698a2601a2108c45d1235083e468882310dd060e1c185b31221017e02f891a81571604055896f12a6204a01dc58102c6167c4b7401d841e060c29086870076040c00e403b8a4200ec54184bf09da0eec272420f97da083c20985210d0e2a0c1dd81b6841f2a0c1dd85210d0e10840db41838a421a1c07b81830076083c077877302622b3a107c5210d0e03d20cdc6f90ef5060e1088a8307761484343819b01ea083c37c8182841f083c108c5210d0e03da107ca8307761484343877b004a1be44a0420d87ce1712104c537040f03ac1d742038e4a0c9c38b40519052014437a420180ee01b4009404b809637145b6817c83df06ac28f41b7835a1dec3b941a5834a06da0bdc17b13a1066e0f780bd833602f20fec1b9020900ce01983cd1235007e5a180eb081a007a0fcc32712210506286814083eb01ac56341f187e610b20d8c4a507ba06c20f7c9570326250a0f6c00700162e8c0be411f823e1cca0e6c5331115065e0e6819705e21d9a0e6c1cd0e950186030891a83c30e4448d41b783121dca0c5cbe905dd05de1ce851d073501161b98044812b059c07788d5000a244c0bb89230ee603843e18325108e0b4471f8653176624dc25d818b012905de203891282cf2dbc00241518c5a2f2a0a7c1510ee5015e66a805681f716b44e940a59266249c47740a19bc20014637814f000a0db460580a50bda2fac0bb81e103d2205c49489371a221b1c36486550cc227843b9809316ce314c3168931066e059c07d8c51124607d45a381b70d3602820f4c4f7148d059e2d480fb014a0db40028337069a059c62882110bfe13dc2bf855f0d0a0a4c25f8b2b0202179c65887a883c3267c3e14177933e1f0c0bb80a50bda24dc68886c70caa2d9c0a78005111230345b4892282ef0014605881682a305243bd414f97d62352083c47702ed03ee1b68385066e2f32052c10701262fac1b98ac9066a0c3c149834d040a03ec0a780a503d205444a781e1078a2dca0a8c5870c3a2b2419a834d06e60294316862b18160c440a8816303da365440941ed8aee22220f5c4f1108907a61b9830f040a211a0f0c22d046e27c2052c0a51532378a052cac9069a2fac1b98335061e0a4c10280fb0b7602940e8c22d046e26e20b3c3731871053e2dc85808287030410b896881e3046408e87b6800314c40004047822e059c0028c2310ee07a40238e0f0369011e6d583a3028600146868167184607445318ca306760ccc0a7887703c23a840da83ab07ce18042e48bb50356025c07881f9008d03c613b821d136e085c4bc897701e225fa0a1c00503d2053c0e88ea102ce2ef45da814282bb10040ae41e9899232c20f0c87702ce192c0e88ae907460eac6548ad316662b4c20781e5073d06a6550839b005e06a20a9c35104f6054c13b41df94f22cec30d418d831a25020ecc48d0cf5075e1a88270839f16ac4ea415f8a32057a0e6c1911069065e195832311bd04e609c8a8283230cac1908832831b066c4d54189832206340c48197135506364a5818d1281072e424883f0d0220ca0dec48f172d02de05b89128377123c5c541b5944630a20d9c7210de506661a882ec813f312404f40c78856031c4874175950e1bc20b1c88d0aee24d20afc039074101a61e48ab680030bf42e586650be2000435d867300d105761d984630d15056e335869902b1000e001888482b3000c23041438a9e06aa09dc1e514a904e62388bec826b20041f38e76812f025c07c8e6082672424591413181de0382075c3e117cd03562548d20816f035407580b7056e24c206ac003125e03540988889126e0ab462788ba82630354498832f126d04be041856281ab04bc46a8889012a0ab445d80d5057a211a097c003125e23544448931184e0e3c1c180b70f86205c45d8423124504866248104819f2fcc00240b3819e073c4884033860e00cc05981de822f11b400240f38b7a09f2070c0050952037e00a8c291251014e029870e802b005463b8004802b235400a861d18be0012064c931126e188448940a19262211c48d81211111005600a861f014202540508005019200545d980c7086229c2050c0050192244c61180151766205c39d89370142036615a888881430dcc0508c3e819f0b0415a888681931cec054c227122502960018840808b081472840378006233a00ac8bb0e76005400282ab0986244a00ac8bb03de244c00a8c250009007e2e783fa802b22ec40b873b002a244c1a780c9003e0e1c49881cd11e1007e39d80150c3a2514498401d80061cd200ac913000a2cfc49b4005925e000e00e8a6701b2121c00f8003008a001401b8130800b127c0028487003e02a400a8133003a31941b4894d0d06237c0f58138808b02a40028487003a319400a804502861ffa022c0a9000a121c00e8c65002a00dc06c801f019e) (ReplayFast.packedGroup 6 0x6a00bc18708da03845c286bd12922d4c00b896880372c145c2804f08da085459e82f30415000604d80030c56144428785150a26155c2ac821d136e02a404f8001003609f45ef866d0c8a019c134888880cf2804504806712b500064db824102c602043b981790002285a0bcc9b704d208444e74001941227d411a8193000226c432789ea82c71cdc38182b70e49027e2ab809b000602a439d816305a607bc0bc85570136000c054862b18c601b40408149013d058e2ac85110a2609f428a850f138e26dc10e847f02c5027e3b9820b0406231c04f41ef82f2156400184f303de2e143c581a483df15642798aad09522e1435e878b03dd05e628885130922000a0b1c9b714160b8441188d4815318ac0544037845a248a001c09b0aae18dc1b885150a1e14442ab89b714a6000c50b82e102f200da04dc50f13a6155c31881630a1e155c2888515069e0d3404d828b042e026c2ab82510ab218bc270818b0201026e2ab82510ab218bc0b1834d069e1384060809b04df062c08141638a1e14542ab85110c62306c0b189b704ee13d4279826f070a0a241b6898b051a16242bb884e851b0b8450d428b8c6226dc4bf82e1101e0a22128c5590aae144428785130a2a0a2c1468631155a0944137828884a314544db85130a22156417082df1406268c1288b85149a09045118b3703c90a3631889b7097e318c3e8880f05120b8416f8a031346094404081488517155c31742898c621924469427d84a2280a13bc5570a2a144413b85110a2a26dc17089d684ef2344137c729145618c20edc26f0b26076a138c21d04de280450185b304d20e0c170820e84df009c0ee8bdf04d2285a108c211046a21fc212888282f31454288880e80a705e4029872484a325741288a0a84bf03d4387424587ce16b44ea4223863a1af204dc4bf0aae13d427980770482088c06180930132026c31583eb0b4e262c14a423d810a38e211bc4a90255049e1b986c1072e2b9a065c46d019504965508032815b015406883e1024e004c09280ac803726dc00d802712a908be13b883e82ef0eec5f18177075d089614489488443232c08d87a6841300140f384e117d6276c1c1891283cf079c4e741fb97de2a0408241e7800a129c0d4877303ab0844491419b81f2066a0d4c005094e11b4208816d035207540d58081051613ac0688b5716be039a0eac005094e11b40b6848d091611240d484110356332c027813718e20754073864716162fec39486ae83ab0b3c1a881e3045e2b341828b0b048d06be254800483170154104415d84ae0dcc341826e812b205c04a873a827f0b7c4d140ab8156065a09dccd305760aa445440ab80760752026c979127208844bd404592ee25ec11b8978807706bc11280ab13ba02ac0028225009a011413e81af007627645b780930c560a4c0ae80f5027608f457181e7130a04fa0aecb6f16d227645f6815d14c609320aec087047a0f9c0bd825311de0bf44e0413b800a06bc1128b6f04fa0114026803b012618ac4ec829301562da407a807b010e0e7c073c25313a102ae00281af044a2dbc049862b04fa0114026803b13b20a4c0558b6f012618ac2cc8e0101ce305c2898ae30276261445d413b81de17e41ec40e796de14dc74540ab800a011411281af16de024c315827d009a00ec4ec829304860e8c073403b812618ac5b7860300760e8c09d403b812618ac301859915b207942f6861d16de03bc6dd824d0032021c0ae864f0a82069c30084fd0ba615f40c58c77145608bc093833b0156030401d8e5318d1062e07781fb026209c45e3415d84be10a40fd404d800a024c315804d13b2180c5b48e0e809b001411280930c562dbc0d7804501de0a4c122804d06962da42c2404d8862061c1c2833916d216141818c77009a078c14e84db0316030410b815c848b2dbc2cc8b690b0a0c0c291821b010e136c1758244844b00140228c75035e0146077822500a1097e4be8b690c0506be0d78005012618ac58080d381a624a20d7c36d16ce04c4515804501de16140d7828d04be03044b5896508061aa2146cb670b3d06be002836d070a0cdc1a080930c5618745b38b6f026209f408a881712620ae43ca859f035e194c734888a84bf03044b84045808a029623b8004808b0014022846d16de024c315828d014a07a43018a5518a6097c19a819f181e1a94147c17b12610296022846d13b20a3c02280930c562dbc23680ef08e60294157848116ce2b246328291034202ec07b429185220a6e632829389020abc05242918b0a029415c89d713320b8c42c428d808a024c3158b6f08da24a414689d9051e09dc15f80a4851f314c1b583350d820c3a146c045012618ac23686030b1e314a00ac01512510116002846d008a0a341c980f4851b001423681d5008a097a144c9d1047e271a022c04503ab211c15d8912808b001402280ef08da04c403d8071154e073625f8b7917210116054827d0342067c038847308da07545d980ef026201ec13e859b008a073412b8769051107560ea817909260a240638ddd17ba08f40f488c083ab03bc076809d1d1a0ccc14681d50cc61d7c1d7428d89260dfc136cb3104d90a2604a8816850f299c7548a671152299c1548cd2850711b452d427d800a09f45b78c2314ce2edc02380c78c0612044ec82ab018d09f613e80a882f3)))) (q (q (ReplayFast.packedGroup 6 0xb410f8313045d015e08180d7168603d41f9812107e101560c380530b7216f402a80570d82261414c825f0d820244027808a80af0eb40c382d70e75015604f815701d6014c2de808d013e01540ab81c902f2063c2dc8067030e24a45a183af1a160fc44ec89a9044a015c0488e771a89019e0e980cb06f20dd4063806681972dec1d580f4811b014c0c7809f0392055c5f18139150e14645248989011a07bc0df81c10832102c07b8773092e15ac2c1899900ce075c36d81190e2d014e3af85810196033c04f81570c62014c07ac055040d032e067811f013e055c31880cb189e040c18a84390f0a0f7c0b88a6302f6261445c40cf823e05b45b387b9051d032e06b82068153013c18a8009011e03ac5ce409f815202ac04f40538c2a014a04fc09f01cd02a6054809f980a26240db409d86660962046c09b16ed01a61f885830ad61d8a023cb850726040a008c19302890026004808700d2023408b804703b6079c07a80ab0022025203dc00903ce01ea046c167015500261d1808d019e045c02481db01ea002473083d881330b8409f408d83b6045c07a800d805e013c1df808c80130024006808c80f7021c540808100f6087402480cf022e061c04e8243048226dc4e381e1013e099467c827b03ba39bc730809701320a243358295029a1a64065898f13e6268416f8285111d032e2188158813f021c0678049043a0204540809d0486271c0f089b7022e10c40c380c11a8e04a40ad81dc813b021c540806993a2045c043825280230e8c29b81170022047c065856100d209dc12d81ad0356063c2dd8137088e05840fc809f013a2c345fb837f05cd01a629b80cb0ac210440f38049019e01a4119807b00e20204009828907b1032e08b81db0002032c0278e2b01ea31c2065c537023e00440008aff0a2a144408b8d6b0e52096c2dd82d3052e07e40fe827e815714dc08f401d803a093a024c11704b601240f380ab02be045c1d180e68157032c28b828d03ce02ac64585fa8157032c08b825b03ce0a341458ccb03b603d42fd8b2d03c605e4055873a81970a2c08b81e70196079c12a8922851b0a2c08b825b051a16f43af8ba9010e047a146c1e70b0a0a2c08b8ccb0196039c03e808715fe30cc10f825510790a2e14581e7150a026c69f86e48517045c12d8033009316f4287875f00910a26060809914510a0e0d480f4814307844804005814200120bbc177000908de11b800482a30544002427d974a0012135c26b000907360e6800484ef0a0c0024107820e001209cc139000909c662d800484df1b2c00241bd837a00120ecc1d9000909a6658800481ab035400242618c0a0012128c897000908fe4848004845b2f0c002422796420012111c7d1000908565ca800484272ff400242118d2e0012107c4e70009082e2718004840b31040024203986e00120fccb57000907be5b5800483cf2da400241e58bce00120edc4bd0009072626f80048383119400241bf88e600120ddc471000906d62358004835312fc0024193894e00120c7c6270009060e260800482f318b4002416d8c5600120b2c4e90009058e272800482af138400240f5800a020c03a808102ae2e1429b84eb0022076407a8c410b7615845ab81e501a2059207ac0f502af00140418cb103f6039a0a5cab5039104ce502895f047e284a072c4c7126d012e00280310df204240258b69178612a455240b1844e055a02dc00509520d540df800500b60d5412b80b106e629fc07240b18266016c52e80b080b7016c0584145955a0012099c005016208145b38c3701c2082a058c005186e03840588b67041504be57c80048173318c00240b1800a0d5425481bf000a02c405c8a74816300141aa84a9038202c412b8373186e038414a8a35061a0b5402a8144823f158c000855c81eb020409740f386d628b2076c75f1751001e35e800716fd037e01e819f163d026e017809a817b00240038029155d017600280ef0952017406f877280bb12a402f8bc3172a017c4cf8187030205fc05e84710d2e00c4076814b00ba03bc4a880f506da3a32076cb3f133e180c5b7829b13b1032e28c8b18814304cc55d4011800a2da40798005019601ec2368ccb00e2028402380e1155a06a40a680111cde152c076810b954e1cea079c00501e6082461440f3800a11b4050816d0356332c070854e81431314002846d02da30a40da85fd0142079c1e581f50d9632c427581ab199601d40a68011021603ca050c1bb0142317451d40f383f61b2c109833306760dac51d811f018603cc073411f83f60f64054c5bd01cd027e00d85bd04c2374a04dc0350209019e301811f13b1009e16a821280372d7c0008b8c802f0d2c51581e30e522cb460d400396a639bc0be40018002276c2ab85110a1e1454000851300061dcc04989b7070603240ca8017142e0b8448888c511520b4c1528870802f0e0c13485b303f2083a001c093030e26dc10e80031432285c13882e10cd619f419640038306276a000c5150a26143c28885590a02026c001800109c2005c13789d301021dcc120831d01de26dc265821d003609a43348679160a062c111830907be08544c2861b058633e4353401b84d2076a00bc5130006000428a89b709c2026c31585590a2208744e389d7004e2c140c58bdf1352261c3368645002e1dcc0c789490482) (q (ReplayFast.packedGroup 6 0xec03d825b0326000c052808d003501ce039818302c901ce10580a500f609b4001803b014a158c03d8d3903960c2c10f40719646004400180598192276a01dc07b00e2021c0088003161e2de44ed8d3b019100460088092803700546e483150a7a09aa008c01b0022029400181870032274c04f89c70a0e00540cf89a90057055c5c286c1161e02244e889bd045627640e780ca802b02ac112401180b20a0c39d801100360164141801501820d34629803a80230164008807d0056069c00d803b06d6314c19a83968023006c0498003002200645e3803b18a60cd4093811280a30d3404e838480230044039809700b2021c001805117f2160401d8beb0b0a02ec4c1826712e902ee0f582b30175014602c80870006014204bc059010e006c14180150006085c028cb6700a101ce01d801b00b2024c0b681e909e6021c1b5846f01e601cc1f48abe80b3025c0d4805917d6267c0d681ab007204240b4801315e2053202cc097003606b40d58039021201645898184812f025c01940bb857e221a04bc0d7035601640d48269035a042412d80cf012e314c5f5834d01761b9204bc01b030a299c04b40d78a6e000c08f401b803601ec08b81ad01ae0e8c09240d7822e06ac0b581db03260fbc140843c819f041c0044097820e005402c80970d8a0614737810a812f041c0bc8cd106de0e141a681130e75016e10c805a80930fdc024409588fa0022034c61d04b5013e06186e31515001e082824f19ae010c003404d800602c2022c1bb028900b610680fe805308140c7859718fd007666a82791015000e0148003014a00b4043855b003a00ca016c2630e76041c001402980060544489400797da00ca001c04d005a000c3608a83000e2e241254003805a013404b8009002a00a4004804f00660c5427d84f30a7a000c10b8044800708e400185c4809f00245c2839301ad00b602680970012076403480cf009e069c13e8d83005a26dc3c5830305e60252027c009009e31c2067c0330356016435e4069809a025c06780df035601a43c540df80120032067c009035a00bc6c14097809a00a404b804f020a00540c380ce81af1b7c39d4097812e00a406b800307b1035e0268b790d7a171204cc1790b89025e02681bf0052061c3b08105002a033a04ac09911a900a6014804d008e1af400a8b52805300a40268095044a013c0564029809a002400a800916a60ebc35e84f3166a00cc04b80290399013608b83a3001203841d1811700121cec02683a30006035c0f38a81152e2fbc2e083e70dbd013610780d70746045c004804d02ea085a026c3a301ae2fbc54b8a81022e013206bc117003601ec019401b822e096c08b83a3001201ec39d801b01ee06e40fc40cf813e089435e8393044a06a45a983d9003216dc0de83ea819714a42a486ab0451003e0078b3c818f143c0bc875f0abd0316030847c815f1bd4195872480c306ec05781bf0ee60184062403583262ae41d48497006a382a062c1bf037602bc048894880c3018402f86f4815f06fc0e081bb044e006402380af016f040c080804f0f5102be1f385c100ad02b65bc80af015902d60df80a503f502be00c85c0815b2e145bc85c4815306bc0b240a38b622742044c04f07be2de2021c0a5008602143b9884706522352021c04313a624c41228102808702940448103020a02c40bc85c30b8e2cec02184988113022408140a181e2088204fc773012b06fc08b8398811b0f1c5404067809e00bc033408b8392089a03ac9c707060282004c1a90012088c0fd406989e6159a004c0e70156039c12d85bb008e051473c80690ee600240fe4069802207544e740578156015a033cb8702ed015e00c825c80ab026c5bf405381ea0eac5a1804987e611f200cc0530007012402a809f02ae2c1c220805900062ddc5df800b168627ba001c09f02ae015402c81c707e20124220847d0a8a193c58385b9031e000c06280af03da015c5888013021204440f88b430246142400c89851169006607289d88007027c0ab805500b2071c1f88049088211f403385450c9e16e40c785bd02f2000c00c4067875204b45134019953a04cc045823b045d000e0e3854507e239d4001837502de36b403380191cd60a1a033c067003300640484067847639ac37a4003888211f40e3854507e201645838671000611545728bd501ee0444746842d047626140918d510dd901262de8055013e055c02481bf033e1b04583824d047610ec5a181030911015604f81c902ae014c0bc85bd031e01543b9806900ea01240df808d0d820c5412383f103c6019c04a408d8d820c2c75f407580a601543b9804900d216f40d186c1002a093411d86f501ee2d4c0188acf039901a604f80550ee606fc0298049031e05e40e481570d82037c06281f5075e0fc41818541040602bc03481050206048405a827504e602b46da80b680d3080c0d0807506260dfc05b83510281015602a8053013e055c2dc808d018e07042ba8be7079e0f4c1d680eb0756040408180a901460804034820318ae0b6408a8cc503621f0a034c103020200a42fd80c300d2086428d8cc51396099c4da40c7813e055c02985bd031e16e40c3805508fa03bc2d486c1018a015c18a804f166214941f88265015e031c5a18101130a09cc240821f05f219bc0ff89bc818f27641f980130402) (ReplayFast.packedGroup 6 0x64001802100020f0c04840218002004c001859b03520fac1e98009013200846a980c101aa02c2010c0130b36002404c80030ee61b7c006400980060064010877300c20f0459780088043000458140198002000c3b980210026009412d8b5b00320e9c1d180231c7610bc07e85ea804b00040d48003004a02e46de80010006088c0a381b6804b096c2de8b2f07b1008e009859b0352000c2e080330ee6088c0178a848043299c009c00100261cea00ec7c30236248a009c1670275003600080ae8017000439d400980021cec02f8cc512a9001e47888bb0d062352000c0010c3a00b2000c02d03520004003848f18ba06bc006800900520794010803d02f2055c40b800b00660214489803b0ee61f0c195884900761dcc0c8832b007e01243298bba80170024000800702ae16ec01b83c5020a00ec3b9802503360632003c1a902c600241e081a902c600740008009045a07940108007001601e409086bf0026011c1fd8496803b00240688750800f06a40b18009000e0f0c009c3e10205001e0048021002600040d48163003a17041e183a5020a008c061812b0352058c00483c303ca00040b2817900761dcc00387e88047315c2bd8579029500760d4800100120084009816502c600340f285b9008608dc6af801d01860f6200ec1a900760d4424b810d1d750036000809b001206a40f283a10a2614642e0800d07ce39c2006c0090002026c0d481e50742144c28c8b5b17da2f6475f4001805a016400e803b02da00040cb8059003a01540068023000203b40138057020603741ca8377062e1844018884301f62752018c0230352016400e800106ee2acc28a800d020603741ca8230804f016400e800d020603740008395004600ec0d4803d02fe0ddc559851509310006011800d020603740828059003a015400481a903ca008401e803b0002009c0bf867115ca05f4088804f06ee043c28480530b0a070c02040278012008c2a98001001a04140818059003a01540d481e50076009c1bb8051034a052403f83e7059e17d45a840278012008c0068105004e00c41e081a4804f003408180dd001200840118553043604140688055007606a40f280c307820694622814880470034013810301a2041402a806319b2008c0614063801206a40f28006804f003408180dd020a016400e805500760024010803d072a009c0bf867102fa013c1bb810f00a608ec031402780b20074006816d00ce040c06e8395007608ec368845a801b016400e816d00120214006837700cd003602c801d00d2002404280dd01a201bc006816d00120084013806680d30034004808500b200740b680370b4a1844560831300cf00ec0cb400d8012021402c801d0076008401e817f02fa0ddc16a800d006e16943088ac1061d018e42180a313a50036004808500b2007401e803b02fe0ddc0d481df01f200840be82d515ca01e40b6800d078a0f642c081f702a6087c22d405987460022028c3c1001100760168631007600f400e817f00a2107c2c04051801206a40f2803d007600740bf8beb00aa010c0a7803d007605fc5f5800900a202140d4802102fa0dac08781e5108e07445f681f307b20d345f24051878a002200ec055007600240d481e5003a016402181490a850076031803b0ee600f42c08b670f7200dc07c805117d600744d4405180120214028406380aa00240d481e50076040c49880630b020f9c0bd83c1018e069400b814880c7015c02ccbeb01a5015e00481a903ca00ec0a48043034901560048021035206bc101826f025616040214053975e2d6201ec03b001200f458f8e9b01b60e8c04281970d8a05fa024c83d023a046c41882370f11011e09e85c0806f040c00483c303f10026004805900aa00b40368157011200dc02380ad00ad00de02a802d00b2019c100803b0012012400c815700d2125c1e880530202022459880770382110403580c300ae170412082331ba633e42b2806313b2261401b889c80d70154016805900ce080401d8009009200640ab8069092e0f440448b3100da04ac2c2805707ca374c2e0406780aa00b4004815700d203441e9808907d5015602a81030012062c0ab802c80b30024016815700b200ec07580b680ab0894004805500c207ea02ac05500ce002202ac00903f6070454180550d820922034c0090076076c0458094805b00ec01689da807306bc1aa815d075100b630e822700d600e404a861d01261dcc0348e55047a02142ad851b0b8a00b41398ade80d700e43b9861d01260324491818301521f0c4948e99102e06cc489406980d6211a01cc61d0126244c30e877300d206d401c8407041209c201cc61d01263ab4489402f805e00e4338818880d70cac489405980360312006c00d077e00bc01d808e80570674015403b819e006e05281bf0076000c54b801b002900ee052801b037e045c1cc82248037067c00d402b807600440158087000601640358911057e1c92035c2bd05761cda02cc011000620d442182c10de900de17f82fd134d00ae00d89cf00f606a44948269006d006e0df802b011a006a015c1171709006e00d80a5022e00644e389a913a62744281802a8077006c0018283010601ac08b8b7900ad006e00d80030022065402c401b8006006c14180830102158c05a82270022000c4ed89d10b6a01d200dc07300e2))) (q (q (ReplayFast.packedGroup 4 0x984098801f00290016005800d125204c43b9812f000a20140aa89a902fe19c40118025007208fc29588b0800b000c49081c503020012006c1a9004200340b14021825e00840138029000b000c0058631000a0b043fe40058006002c00280b28053000c49840278302205a010c00b1252009c0aa802900ba085410889a900422522014c00b1252009c0988913064e1bcc32e868f056a0cac46a8889108e12840cc8eac804f002c0988772803706a400d8162804b0004032401580060052011c1af14810086015804a80130024421401f80022252001c1670006244a00cc65b1291001e0d480010816106c01a4003803e002c00c80030ee60c9c1558006803f0364005401982ce244c00183210ee5004e16e80a1002205244cc400d803611f2004c0130b360024006817314d1003600080130012095c128800301c603a4006801f003216f437580b08033004c00c859b05e9007e00981af00b5003600980e3001209445ad857b0026000c00680cd06a202c2006c003032d002600080130b36002404c8003003e03043b9802101ee0032010c0010032000c009859b00120264010804d01d20184747842f05e617ec2e0401f8026008407480e30b36002404c801f1af6013200fc1af002600842cd80090132000c00c80b1000202fc00f86068043) (ReplayFast.packedGroup 2 0x1dcc00380a7000a017c00c89688013006c3b9891300160aac001800b06420cac1608009116e23bc09a80b2800f1f0c002c005008a001c000800b0262001405e8a5e800f002c0988773000a079c494823500be252c0038014800b06a40b1800b0002001411682610262003410981ef06a6003c00a400d8016)) (q (ReplayFast.packedGroup 1 0x2352004c00b057e211a003c0031262244c160800a800b000400580050012004400380a70ee600340a281bb12d2051c00e8998801b002c00080090022) (ReplayFast.packedGroup 0 0x8005035e050c0018005000e00a40d7819300221dcc0098009002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23146 : (runProg 6 (evenMask 217) (s23146,get4 s23146 0) p23146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h16 h40 h60 h62 h80 h88 h92 h99 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u28 := (R (R (R (R (R Z7436 u16 16) u40 40) u80 80) u92 92) u104 104)
  have good : Claims4 f s23146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5267,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u17 17),(R (R Z7743 u40 40) u104 104),(R Z959 u17 17),(R Z959 u17 17)⟩,Z2151,(R Z3047 u124 124)⟩,⟨⟨Z184,Z5495,Z184,Z184⟩,(R Z1147 u88 88),(R Z2294 u124 124),Z3591⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5734,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,Z1376,Z2522,Z4809⟩,⟨⟨Z562,(R (R Z7015 u40 40) u104 104),Z562,Z562⟩,Z1606,(R (R Z2784 u102 102) u126 126),(R (R Z5071 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5321,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u28 Z991 28),Z2180,Z3273⟩,⟨⟨(R Z244 u77 77),Z5531,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u24 Z1203 24),(R u45 (R u38 Z2334 38) 45),Z3759⟩,⟨⟨Z478,(R (R Z5847 u60 60) u124 124),Z478,Z478⟩,(R u28 Z1419 28),(R u113 Z2558 113),Z4853⟩,⟨⟨Z606,(R (R Z7265 u40 40) u104 104),Z606,Z606⟩,(R (R Z1763 u97 97) u102 102),Z2831,(R (R Z5113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5409 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1025,(R u99 Z2224 99),Z3351⟩,⟨⟨(R Z297 u102 102),(R (R Z5595 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,(R u24 Z1221 24),(R u109 Z2411 109),Z3875⟩,⟨⟨Z504,(R (R Z6764 u16 16) u80 80),Z504,Z504⟩,Z1500,(R u113 (R u99 Z2615 99) 113),Z4920⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z7417 u16 16) u80 80),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u99 Z1852 99),(R (R Z2889 u88 88) u104 104),(R (R Z5188 u62 62) u126 126)⟩⟩,⟨⟨⟨Z161,Z5447,Z161,Z161⟩,(R u93 Z1088 93),(R Z2265 u60 60),Z3465⟩,⟨⟨(R u103 Z341 103),(R (R Z5661 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u28 Z1322 28),Z2473,Z4769⟩,⟨⟨Z542,(R (R Z6862 u40 40) u104 104),Z542,Z542⟩,(R u29 Z1565 29),(R Z2678 u124 124),Z5005⟩,⟨⟨(R Z908 u17 17),(R (R Z7470 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,(R u103 (R u99 Z2016 99) 103),Z2992,(R (R Z5220 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5299,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z7798 u40 40) u104 104),Z969,Z969⟩,Z2159,Z3211⟩,⟨⟨Z188,(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),Z188,Z188⟩,(R u24 Z1158 24),(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3637⟩,⟨⟨(R u65 Z434 65),Z5738,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1404,(R u49 Z2530 49),Z4815⟩,⟨⟨Z567,(R (R Z7075 u16 16) u80 80),Z567,Z567⟩,(R (R Z1655 u80 80) u92 92),Z2796,(R (R Z5085 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5337 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z997 28),Z2185,Z3299⟩,⟨⟨(R u38 Z263 38),(R (R Z5539 u60 60) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,(R u24 Z1207 24),(R u109 Z2359 109),Z3764⟩,⟨⟨Z489,(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),Z489,Z489⟩,(R u28 Z1427 28),(R u49 Z2577 49),Z4858⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u99 Z1800 99),Z2840,Z5126⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5416 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1038 u88 88),Z2238,Z3390⟩,⟨⟨Z308,(R (R Z5635 u60 60) u124 124),Z308,Z308⟩,(R u29 Z1255 29),(R u109 Z2421 109),Z3885⟩,⟨⟨Z508,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z508,Z508⟩,(R u29 Z1508 29),(R Z2650 u60 60),Z4941⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7446 u16 16) u80 80),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1860,Z2893,Z5194⟩⟩,⟨⟨⟨Z167,Z5453,Z167,Z167⟩,(R u24 Z1108 24),Z2272,Z3491⟩,⟨⟨(R u103 Z345 103),Z5694,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1352,(R (R Z2485 u80 80) u104 104),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z546,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z546,Z546⟩,(R u29 Z1569 29),(R u113 Z2708 113),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨Z923,(R (R Z7478 u16 16) u80 80),Z923,Z923⟩,(R u103 Z2023 103),(R Z2997 u126 126),(R (R Z5232 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5307 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R Z7804 u40 40) u104 104),Z980,Z980⟩,Z2170,Z3242⟩,⟨⟨Z192,(R (R Z5518 u60 60) u124 124),Z192,Z192⟩,Z1190,(R u109 Z2318 109),Z3716⟩,⟨⟨(R u65 Z447 65),(R (R Z5747 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1409 u92 92),(R u113 Z2550 113),Z4825⟩,⟨⟨Z574,(R (R Z7148 u40 40) u104 104),Z574,Z574⟩,(R u38 Z1723 38),Z2817,Z5090⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5349 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u28 Z1003 28),Z2189,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z281,(R (R Z5569 u60 60) u124 124),Z281,Z281⟩,(R u24 Z1212 24),(R u45 Z2383 45),Z3825⟩,⟨⟨Z496,(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),Z496,Z496⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u49 Z2590 49),(R (R Z4887 u62 62) u126 126)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z7372 u40 40) u104 104),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,Z1818,(R u24 Z2853 24),Z5142⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5429 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u29 Z1044 29),Z2246,Z3430⟩,⟨⟨(R u103 Z330 103),(R (R Z5647 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u93 Z1286 93),Z2435,Z4740⟩,⟨⟨Z512,Z6811,Z512,Z512⟩,(R u93 Z1531 93),Z2661,(R (R Z4964 u62 62) u126 126)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u109 (R u103 Z1911 103) 109),(R u113 Z2933 113),(R (R Z5206 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z5461 u60 60) u124 124),Z175,Z175⟩,Z1139,Z2279,Z3503⟩,⟨⟨Z354,(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),Z354,Z354⟩,(R Z1356 u92 92),(R u49 Z2492 49),Z4787⟩,⟨⟨Z551,(R (R Z6943 u16 16) u80 80),Z551,Z551⟩,(R u93 Z1583 93),(R u113 Z2726 113),Z5046⟩,⟨⟨Z929,Z7552,Z929,Z929⟩,(R u109 Z2115 109),(R Z3023 u60 60),(R (R Z5245 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5311 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u81 81),(R (R Z7811 u40 40) u104 104),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2176,(R Z3261 u125 125)⟩,⟨⟨(R u65 Z226 65),Z5525,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1197 u88 88),Z2329,Z3729⟩,⟨⟨Z471,(R (R Z5771 u60 60) u124 124),Z471,Z471⟩,(R u28 Z1414 28),(R u113 Z2554 113),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨(R u28 Z581 28),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u28 Z581 28),(R u28 Z581 28)⟩,(R (R Z1759 u97 97) u102 102),Z2822,Z5101⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5376,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u24 Z1008 24),(R u99 Z2217 99),Z3317⟩,⟨⟨Z290,(R (R Z5582 u62 62) u126 126),Z290,Z290⟩,(R u24 Z1217 24),(R u45 Z2395 45),Z3854⟩,⟨⟨Z500,(R (R Z6723 u40 40) u104 104),Z500,Z500⟩,(R u93 Z1489 93),(R u113 Z2605 113),(R (R Z4899 u62 62) u126 126)⟩,⟨⟨Z714,(R (R Z7405 u16 16) u80 80),Z714,Z714⟩,Z1838,Z2868,(R (R Z5176 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z5440 u60 60) u124 124),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,(R u93 Z1076 93),Z2253,Z3456⟩,⟨⟨Z334,(R (R Z5652 u62 62) u126 126),Z334,Z334⟩,(R u93 Z1299 93),(R (R Z2459 u16 16) u40 40),Z4753⟩,⟨⟨Z531,(R (R Z6857 u40 40) u104 104),Z531,Z531⟩,Z1553,Z2670,(R (R Z4977 u62 62) u126 126)⟩,⟨⟨Z894,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z894,Z894⟩,(R u38 Z1943 38),(R (R Z2969 u60 60) u62 62),Z5210⟩⟩,⟨⟨⟨Z180,Z5488,Z180,Z180⟩,(R Z1143 u88 88),(R Z2289 u124 124),Z3547⟩,⟨⟨Z380,(R (R Z5714 u60 60) u124 124),Z380,Z380⟩,Z1360,(R u113 Z2511 113),Z4799⟩,⟨⟨Z557,(R (R Z7009 u40 40) u104 104),Z557,Z557⟩,(R u93 Z1593 93),Z2764,Z5058⟩,⟨⟨(R Z933 u81 81),(R (R Z7611 u40 40) u104 104),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u109 Z2128 109),Z3042,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5274 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z960 u17 17),(R (R Z7745 u40 40) u104 104),(R Z960 u17 17),(R Z960 u17 17)⟩,Z2152,(R Z3048 u124 124)⟩,⟨⟨Z185,(R (R Z5496 u60 60) u124 124),Z185,Z185⟩,Z1148,(R u45 Z2297 45),Z3595⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5735 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,Z1380,(R u49 Z2525 49),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨Z563,Z7028,Z563,Z563⟩,(R u28 (R u24 Z1624 24) 28),(R (R Z2785 u102 102) u126 126),Z5073⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5324 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u28 (R u24 Z994 24) 28),Z2182,Z3274⟩,⟨⟨Z247,Z5535,Z247,Z247⟩,(R u24 Z1204 24),(R u45 Z2336 45),Z3760⟩,⟨⟨Z483,(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),Z483,Z483⟩,(R u28 Z1421 28),Z2574,Z4855⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z7269 u40 40) u104 104),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R u103 (R u99 Z1796 99) 103),(R u103 Z2832 103),Z5123⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5412 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1031,Z2225,Z3352⟩,⟨⟨(R Z298 u102 102),Z5602,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u24 Z1222 24),(R u109 Z2412 109),Z3880⟩,⟨⟨Z505,(R (R Z6771 u40 40) u104 104),Z505,Z505⟩,(R u29 Z1503 29),(R u113 Z2616 113),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R Z722 u77 77),(R (R Z7419 u16 16) u80 80),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u99 Z1853 99),(R (R Z2890 u88 88) u104 104),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨Z162,Z5448,Z162,Z162⟩,(R Z1091 u81 81),(R Z2266 u60 60),Z3467⟩,⟨⟨(R u103 Z342 103),Z5662,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u28 Z1323 28),(R Z2482 u104 104),Z4770⟩,⟨⟨Z543,Z6863,Z543,Z543⟩,(R u29 Z1566 29),(R Z2679 u124 124),Z5006⟩,⟨⟨Z920,(R (R Z7471 u16 16) u80 80),Z920,Z920⟩,(R u103 Z2019 103),(R (R Z2993 u124 124) u126 126),Z5221⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5300 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z7800 u40 40) u104 104),Z970,Z970⟩,Z2164,(R Z3234 u61 61)⟩,⟨⟨Z189,(R (R Z5507 u60 60) u124 124),Z189,Z189⟩,Z1167,(R u109 Z2313 109),Z3672⟩,⟨⟨(R u65 Z440 65),(R (R Z5740 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1406,(R u49 Z2531 49),Z4822⟩,⟨⟨(R u28 Z568 28),(R (R Z7078 u16 16) u80 80),(R u28 Z568 28),(R u28 Z568 28)⟩,(R (R Z1656 u80 80) u88 88),(R Z2810 u39 39),(R (R Z5086 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5338 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z998 28),Z2186,Z3300⟩,⟨⟨(R u38 Z267 38),Z5547,(R u38 Z267 38),(R u38 Z267 38)⟩,(R u24 Z1209 24),(R u109 Z2362 109),Z3793⟩,⟨⟨Z491,(R (R Z5861 u60 60) u124 124),Z491,Z491⟩,(R u28 Z1430 28),(R u49 Z2579 49),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z7300 u16 16) u80 80),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u103 (R u99 Z1808 99) 103),Z2841,Z5127⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5420,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1039 u92 92),Z2242,Z3412⟩,⟨⟨(R Z323 u39 39),(R (R Z5636 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u29 Z1260 29),(R u109 (R u103 Z2422 103) 109),Z4735⟩,⟨⟨Z509,(R (R Z6786 u16 16) u80 80),Z509,Z509⟩,(R u93 Z1527 93),Z2651,(R (R Z4949 u60 60) u124 124)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7450 u16 16) u80 80),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1864,(R u49 Z2895 49),Z5197⟩⟩,⟨⟨⟨Z172,Z5457,Z172,Z172⟩,Z1127,Z2273,Z3493⟩,⟨⟨(R u103 Z346 103),(R (R Z5695 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1353,(R (R Z2486 u80 80) u104 104),Z4784⟩,⟨⟨Z547,(R (R Z6939 u16 16) u80 80),Z547,Z547⟩,(R u93 Z1580 93),(R u113 Z2713 113),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨Z924,(R (R Z7481 u16 16) u80 80),Z924,Z924⟩,(R (R u103 Z2027 103) u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z5233 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5308 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z983 u81 81),(R (R Z7806 u40 40) u104 104),(R Z983 u81 81),(R Z983 u81 81)⟩,Z2171,Z3244⟩,⟨⟨Z193,(R (R Z5519 u62 62) u126 126),Z193,Z193⟩,Z1193,(R u109 Z2319 109),Z3719⟩,⟨⟨(R Z455 u77 77),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,(R Z1410 u92 92),(R u113 Z2551 113),Z4826⟩,⟨⟨(R u28 Z575 28),(R (R Z7151 u40 40) u104 104),(R u28 Z575 28),(R u28 Z575 28)⟩,(R Z1736 u33 33),(R u103 Z2819 103),Z5098⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5360 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u28 Z1004 28),(R Z2210 u35 35),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z284,Z5573,Z284,Z284⟩,(R u24 Z1213 24),(R u45 Z2385 45),Z3830⟩,⟨⟨Z497,(R (R Z5870 u60 60) u124 124),Z497,Z497⟩,(R u93 Z1484 93),(R u113 Z2602 113),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7398 u16 16) u80 80),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1832,(R u24 Z2855 24),(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5431,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1050 29),Z2247,Z3451⟩,⟨⟨Z331,(R (R Z5648 u62 62) u126 126),Z331,Z331⟩,(R u93 Z1287 93),(R Z2456 u40 40),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨Z518,Z6817,Z518,Z518⟩,(R u93 Z1532 93),Z2664,Z4968⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u109 (R u103 Z1912 103) 109),(R u113 Z2934 113),Z5207⟩⟩,⟨⟨⟨Z176,Z5469,Z176,Z176⟩,Z1140,Z2281,Z3506⟩,⟨⟨(R u24 Z356 24),(R (R Z5706 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,(R Z1357 u92 92),(R u113 Z2506 113),Z4788⟩,⟨⟨Z554,(R (R Z6945 u16 16) u80 80),Z554,Z554⟩,(R u93 Z1590 93),(R Z2731 u125 125),(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126)⟩,⟨⟨(R Z930 u81 81),(R (R Z7605 u40 40) u104 104),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u109 Z2116 109),Z3037,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5313,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z988 u81 81),(R (R Z7812 u40 40) u104 104),(R Z988 u81 81),(R Z988 u81 81)⟩,Z2177,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z227 65),Z5526,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1198 u88 88),(R u45 Z2330 45),Z3733⟩,⟨⟨Z472,(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),Z472,Z472⟩,(R u28 Z1415 28),(R u113 Z2555 113),Z4838⟩,⟨⟨(R u28 Z585 28),(R (R Z7195 u16 16) u80 80),(R u28 Z585 28),(R u28 Z585 28)⟩,(R (R Z1760 u97 97) u102 102),(R u103 Z2823 103),Z5103⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5379 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1009 28),Z2219,Z3321⟩,⟨⟨Z294,(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),Z294,Z294⟩,(R u24 Z1218 24),(R u45 Z2398 45),Z3857⟩,⟨⟨Z501,Z6735,Z501,Z501⟩,(R u93 Z1490 93),(R u113 Z2612 113),(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z7410 u16 16) u80 80),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u99 Z1846 99),Z2871,(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z5441 u62 62) u126 126),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u93 Z1077 93),Z2255,Z3460⟩,⟨⟨(R u103 Z335 103),Z5656,(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1304 u81 81),(R (R Z2460 u16 16) u40 40),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨Z536,(R (R Z6858 u40 40) u104 104),Z536,Z536⟩,(R u29 Z1555 29),Z2673,(R (R Z4988 u60 60) u124 124)⟩,⟨⟨(R Z905 u17 17),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R Z905 u17 17),(R Z905 u17 17)⟩,(R (R u38 Z1948 38) u40 40),(R Z2970 u60 60),Z5211⟩⟩,⟨⟨⟨Z181,Z5490,Z181,Z181⟩,(R Z1144 u88 88),(R Z2291 u124 124),Z3582⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5715 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u28 Z1368 28),(R u113 Z2512 113),Z4800⟩,⟨⟨Z559,(R (R Z7010 u40 40) u104 104),Z559,Z559⟩,(R u93 Z1594 93),Z2773,Z5062⟩,⟨⟨(R Z934 u81 81),Z7612,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z2133 u97 97),Z3043,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5295 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z967,(R (R Z7746 u40 40) u104 104),Z967,Z967⟩,Z2156,(R Z3049 u124 124)⟩,⟨⟨Z186,(R (R Z5501 u62 62) u126 126),Z186,Z186⟩,(R u24 Z1154 24),(R u45 Z2298 45),Z3613⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5736 u62 62) u126 126),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,Z1401,(R u49 Z2526 49),(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z564,(R (R Z7069 u16 16) u80 80),Z564,Z564⟩,(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R Z2786 u102 102) u126 126),Z5077⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5325 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 Z995 24),Z2183,Z3284⟩,⟨⟨Z261,Z5536,Z261,Z261⟩,(R u24 Z1205 24),(R u45 (R u38 Z2338 38) 45),Z3762⟩,⟨⟨Z486,(R (R Z5851 u60 60) u124 124),Z486,Z486⟩,(R u28 Z1424 28),Z2575,(R (R Z4856 u60 60) u124 124)⟩,⟨⟨(R Z613 u80 80),(R (R Z7271 u40 40) u104 104),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u103 (R u99 Z1797 99) 103),(R u103 Z2833 103),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5413 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1036 u88 88) u92 92),(R u99 Z2229 99),Z3357⟩,⟨⟨(R Z299 u102 102),(R (R Z5605 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,(R u24 Z1224 24),(R u109 (R u103 Z2419 103) 109),Z3881⟩,⟨⟨Z506,(R (R Z6779 u16 16) u80 80),Z506,Z506⟩,(R u29 Z1505 29),(R u113 (R u99 Z2617 99) 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z724,(R (R Z7422 u16 16) u80 80),Z724,Z724⟩,(R u99 Z1854 99),(R (R Z2891 u88 88) u104 104),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z5451 u60 60) u124 124),Z165,Z165⟩,Z1095,Z2269,Z3488⟩,⟨⟨Z343,(R (R Z5669 u60 60) u124 124),Z343,Z343⟩,Z1327,(R (R Z2483 u80 80) u104 104),Z4773⟩,⟨⟨Z544,(R (R Z6902 u16 16) u80 80),Z544,Z544⟩,(R u29 Z1567 29),(R Z2680 u124 124),Z5007⟩,⟨⟨Z921,(R (R Z7472 u16 16) u80 80),Z921,Z921⟩,(R u103 (R u99 Z2021 99) 103),(R (R Z2994 u124 124) u126 126),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5301 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R (R Z7802 u40 40) u104 104),Z971,Z971⟩,Z2165,(R Z3235 u61 61)⟩,⟨⟨Z190,(R (R Z5508 u62 62) u126 126),Z190,Z190⟩,Z1186,(R u109 Z2314 109),Z3675⟩,⟨⟨(R u65 Z441 65),(R (R Z5741 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1407 u92 92),(R u49 Z2532 49),(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z569,Z7101,Z569,Z569⟩,(R (R (R Z1657 u80 80) u88 88) u92 92),(R Z2813 u39 39),Z5088⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5339,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 (R u24 Z1000 24) 28),Z2187,Z3310⟩,⟨⟨Z275,(R (R Z5549 u62 62) u126 126),Z275,Z275⟩,(R u24 Z1210 24),(R (R Z2381 u102 102) u126 126),Z3794⟩,⟨⟨Z492,(R (R Z5864 u62 62) u126 126),Z492,Z492⟩,(R (R u28 Z1439 28) u60 60),(R u49 Z2586 49),(R (R Z4866 u62 62) u126 126)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z7303 u16 16) u80 80),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u103 (R u99 Z1809 99) 103),(R u24 Z2844 24),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5427,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1040 u88 88) u92 92),Z2243,Z3417⟩,⟨⟨Z328,(R (R Z5640 u60 60) u124 124),Z328,Z328⟩,(R u29 Z1261 29),(R u109 (R u103 Z2423 103) 109),Z4737⟩,⟨⟨Z510,(R (R Z6787 u16 16) u80 80),Z510,Z510⟩,(R u93 Z1528 93),(R Z2652 u60 60),Z4952⟩,⟨⟨(R Z750 u13 13),(R (R Z7452 u16 16) u80 80),(R Z750 u13 13),(R Z750 u13 13)⟩,(R Z1870 u104 104),(R u113 Z2921 113),Z5204⟩⟩,⟨⟨⟨Z173,Z5458,Z173,Z173⟩,Z1128,Z2275,Z3495⟩,⟨⟨Z347,(R (R Z5696 u62 62) u126 126),Z347,Z347⟩,(R Z1354 u92 92),(R (R Z2487 u80 80) u104 104),Z4785⟩,⟨⟨Z548,(R (R Z6940 u16 16) u80 80),Z548,Z548⟩,(R u93 Z1581 93),(R u113 Z2714 113),(R (R Z5039 u60 60) u124 124)⟩,⟨⟨Z926,(R (R Z7482 u16 16) u80 80),Z926,Z926⟩,(R u45 Z2084 45),Z2999,Z5243⟩⟩⟩,⟨⟨⟨⟨Z35,Z5309,Z35,Z35⟩,⟨(R Z984 u81 81),(R (R Z7808 u40 40) u104 104),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2174,(R Z3258 u125 125)⟩,⟨⟨(R u1 Z195 1),Z5520,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1195 u88 88),(R u109 Z2322 109),Z3722⟩,⟨⟨Z459,(R (R Z5751 u60 60) u124 124),Z459,Z459⟩,(R Z1411 u92 92),(R u113 Z2552 113),Z4827⟩,⟨⟨(R u28 Z579 28),(R (R Z7173 u16 16) u80 80),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1752,Z2820,(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5370 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 (R u24 Z1006 24) 28),Z2212,(R Z3315 u124 124)⟩,⟨⟨Z285,(R (R Z5574 u60 60) u124 124),Z285,Z285⟩,(R u24 Z1215 24),(R u45 Z2386 45),Z3847⟩,⟨⟨Z498,(R (R Z5871 u62 62) u126 126),Z498,Z498⟩,(R u93 Z1485 93),(R u113 Z2603 113),(R (R Z4895 u60 60) u124 124)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z7401 u16 16) u80 80),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1833,(R u24 Z2858 24),Z5147⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5432,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R u29 Z1051 29),Z2249,Z3452⟩,⟨⟨Z332,(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),Z332,Z332⟩,(R u93 Z1292 93),(R (R Z2457 u16 16) u40 40),Z4750⟩,⟨⟨Z519,(R (R Z6840 u40 40) u104 104),Z519,Z519⟩,(R u93 Z1534 93),Z2666,Z4973⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u109 Z1917 109),(R Z2942 u125 125),Z5208⟩⟩,⟨⟨⟨Z178,(R (R Z5470 u60 60) u124 124),Z178,Z178⟩,Z1141,Z2283,Z3545⟩,⟨⟨(R u24 Z359 24),(R (R Z5707 u62 62) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,Z1358,(R u113 Z2507 113),(R (R Z4796 u60 60) u124 124)⟩,⟨⟨Z555,Z6954,Z555,Z555⟩,(R u93 Z1591 93),Z2734,(R (R Z5055 u60 60) u124 124)⟩,⟨⟨(R Z931 u81 81),(R (R Z7607 u40 40) u104 104),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u109 Z2121 109),Z3038,Z5254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5314,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z7817 u40 40) u104 104),Z989,Z989⟩,Z2178,Z3264⟩,⟨⟨(R u65 Z232 65),(R (R Z5529 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1199 u88 88),(R u45 (R u38 Z2331 38) 45),Z3756⟩,⟨⟨Z475,(R (R Z5787 u60 60) u124 124),Z475,Z475⟩,(R u28 Z1416 28),(R u113 Z2556 113),(R (R Z4846 u60 60) u124 124)⟩,⟨⟨Z593,(R (R Z7199 u16 16) u80 80),Z593,Z593⟩,(R (R Z1761 u97 97) u102 102),(R u103 Z2827 103),Z5111⟩⟩,⟨⟨⟨Z87,(R (R Z5400 u60 60) u124 124),Z87,Z87⟩,Z1018,(R u99 Z2220 99),Z3333⟩,⟨⟨(R Z295 u102 102),(R (R Z5585 u60 60) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u24 Z1219 24),(R u109 Z2409 109),Z3866⟩,⟨⟨Z502,Z6742,Z502,Z502⟩,(R u93 Z1493 93),(R u113 (R u99 Z2613 99) 113),(R (R Z4902 u60 60) u124 124)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u99 Z1847 99),Z2877,(R (R Z5181 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z5442,Z141,Z141⟩,(R u93 Z1082 93),Z2257,Z3462⟩,⟨⟨(R u103 Z336 103),Z5657,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1307,(R (R Z2461 u16 16) u40 40),Z4767⟩,⟨⟨Z539,(R (R Z6860 u40 40) u104 104),Z539,Z539⟩,(R u29 Z1556 29),(R Z2675 u124 124),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨(R Z906 u17 17),(R (R Z7468 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,(R u38 Z1949 38),(R (R Z2972 u60 60) u62 62),Z5218⟩⟩,⟨⟨⟨Z182,(R (R Z5491 u60 60) u124 124),Z182,Z182⟩,(R Z1145 u88 88),(R Z2292 u124 124),Z3585⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5732,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u28 Z1369 28),(R u113 Z2515 113),Z4801⟩,⟨⟨Z560,(R (R Z7011 u40 40) u104 104),Z560,Z560⟩,(R u93 Z1595 93),(R (R Z2781 u102 102) u126 126),Z5069⟩,⟨⟨(R Z957 u17 17),Z7614,(R Z957 u17 17),(R Z957 u17 17)⟩,Z2136,Z3044,(R (R Z5265 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5296 u62 62) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z968,(R (R Z7797 u40 40) u104 104),Z968,Z968⟩,Z2158,(R Z3050 u124 124)⟩,⟨⟨Z187,(R (R Z5503 u60 60) u124 124),Z187,Z187⟩,(R u24 Z1155 24),(R u45 Z2306 45),Z3633⟩,⟨⟨(R u1 Z408 1),Z5737,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1402,(R u49 Z2528 49),Z4812⟩,⟨⟨Z565,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z565,Z565⟩,(R (R Z1654 u88 88) u92 92),Z2787,Z5084⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5329,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u24 Z996 24),Z2184,Z3298⟩,⟨⟨(R u38 Z262 38),Z5538,(R u38 Z262 38),(R u38 Z262 38)⟩,(R u24 Z1206 24),(R u109 Z2356 109),Z3763⟩,⟨⟨Z488,(R (R Z5857 u60 60) u124 124),Z488,Z488⟩,(R u28 Z1425 28),(R u49 Z2576 49),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z7294 u16 16) u80 80),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R u103 (R u99 Z1798 99) 103),Z2835,(R (R Z5125 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1037 u88 88) u92 92),(R u99 Z2235 99),Z3385⟩,⟨⟨Z300,(R (R Z5614 u60 60) u124 124),Z300,Z300⟩,(R u24 Z1226 24),(R u109 Z2420 109),Z3882⟩,⟨⟨Z507,(R (R Z6780 u16 16) u80 80),Z507,Z507⟩,(R u29 Z1506 29),Z2647,Z4938⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1859,(R (R Z2892 u88 88) u104 104),Z5193⟩⟩,⟨⟨⟨Z166,(R (R Z5452 u62 62) u126 126),Z166,Z166⟩,(R u24 Z1107 24),Z2270,Z3489⟩,⟨⟨(R u103 Z344 103),(R (R Z5690 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1343,(R Z2484 u80 80),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨Z545,(R (R Z6936 u16 16) u80 80),Z545,Z545⟩,(R u29 Z1568 29),(R u49 Z2682 49),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨Z922,(R (R Z7473 u16 16) u80 80),Z922,Z922⟩,(R u103 (R u99 Z2022 99) 103),(R (R Z2995 u124 124) u126 126),Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R (R Z7803 u40 40) u104 104),Z979,Z979⟩,Z2166,(R Z3237 u61 61)⟩,⟨⟨Z191,Z5514,Z191,Z191⟩,Z1187,(R u109 Z2315 109),Z3708⟩,⟨⟨(R u65 Z446 65),Z5742,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1408 u92 92),(R u113 Z2549 113),(R (R Z4824 u62 62) u126 126)⟩,⟨⟨(R u28 Z573 28),(R (R Z7145 u40 40) u104 104),(R u28 Z573 28),(R u28 Z573 28)⟩,(R (R (R Z1658 u80 80) u88 88) u92 92),(R u103 Z2816 103),Z5089⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5348,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u24 Z1002 24),Z2188,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z276,Z5566,Z276,Z276⟩,(R u24 Z1211 24),Z2382,Z3823⟩,⟨⟨Z495,(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),Z495,Z495⟩,(R u29 Z1468 29),(R u49 Z2588 49),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z7370 u40 40) u104 104),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u99 (R Z1815 u97 97) 99),(R u24 Z2847 24),(R (R Z5136 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z5428 u60 60) u124 124),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R (R Z1041 u88 88) u92 92),Z2244,Z3427⟩,⟨⟨Z329,(R (R Z5644 u60 60) u124 124),Z329,Z329⟩,(R u93 Z1281 93),(R u109 Z2424 109),Z4738⟩,⟨⟨Z511,Z6801,Z511,Z511⟩,(R u93 Z1529 93),Z2660,(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1871,(R u113 Z2927 113),(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨Z174,Z5460,Z174,Z174⟩,Z1131,Z2277,Z3498⟩,⟨⟨Z353,(R (R Z5702 u60 60) u124 124),Z353,Z353⟩,(R Z1355 u92 92),(R u49 Z2490 49),Z4786⟩,⟨⟨Z550,(R (R Z6941 u16 16) u80 80),Z550,Z550⟩,(R u93 Z1582 93),(R u113 Z2720 113),(R (R Z5044 u60 60) u124 124)⟩,⟨⟨Z927,(R (R Z7487 u16 16) u80 80),Z927,Z927⟩,(R u109 Z2110 109),Z3018,(R (R Z5244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u81 81),(R (R Z7809 u40 40) u104 104),(R Z985 u81 81),(R Z985 u81 81)⟩,Z2175,(R Z3260 u125 125)⟩,⟨⟨(R u65 Z221 65),Z5521,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1196 u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3726⟩,⟨⟨Z465,(R (R Z5752 u62 62) u126 126),Z465,Z465⟩,Z1412,(R u113 Z2553 113),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨Z580,(R (R Z7192 u16 16) u80 80),Z580,Z580⟩,Z1753,(R u103 Z2821 103),(R (R Z5100 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5371 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 (R u24 Z1007 24) 28),(R Z2214 u35 35),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z287,(R (R Z5581 u60 60) u124 124),Z287,Z287⟩,(R u24 Z1216 24),(R u45 Z2394 45),Z3850⟩,⟨⟨Z499,(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),Z499,Z499⟩,(R u93 Z1486 93),(R u113 (R u99 Z2604 99) 113),(R (R Z4898 u60 60) u124 124)⟩,⟨⟨(R Z696 u13 13),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R Z696 u13 13),(R Z696 u13 13)⟩,Z1834,Z2867,(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5439,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1070 93),Z2251,Z3455⟩,⟨⟨(R u103 Z333 103),(R (R Z5651 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u93 Z1293 93),(R Z2458 u16 16),Z4751⟩,⟨⟨Z522,(R (R Z6856 u40 40) u104 104),Z522,Z522⟩,(R Z1552 u126 126),Z2667,(R (R Z4976 u60 60) u124 124)⟩,⟨⟨(R Z776 u77 77),(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u38 Z1931 38),Z2946,Z5209⟩⟩,⟨⟨⟨Z179,(R (R Z5471 u62 62) u126 126),Z179,Z179⟩,(R Z1142 u88 88),Z2286,Z3546⟩,⟨⟨(R u24 Z365 24),Z5711,(R u24 Z365 24),(R u24 Z365 24)⟩,(R Z1359 u92 92),(R u113 Z2508 113),(R (R Z4797 u62 62) u126 126)⟩,⟨⟨Z556,(R (R Z6993 u40 40) u104 104),Z556,Z556⟩,(R u93 Z1592 93),(R u38 Z2750 38),(R (R Z5056 u62 62) u126 126)⟩,⟨⟨(R Z932 u81 81),(R (R Z7608 u40 40) u104 104),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u109 Z2122 109),Z3041,(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5316,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u24 Z990 24),Z2179,Z3272⟩,⟨⟨(R u65 Z233 65),(R (R Z5530 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u24 Z1202 24),(R u45 Z2333 45),Z3758⟩,⟨⟨Z476,(R (R Z5840 u60 60) u124 124),Z476,Z476⟩,(R u28 Z1418 28),(R u113 Z2557 113),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨Z600,(R (R Z7201 u16 16) u80 80),Z600,Z600⟩,(R Z1762 u97 97),(R u103 Z2830 103),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5405 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1019,(R u99 Z2223 99),Z3339⟩,⟨⟨(R Z296 u102 102),(R (R Z5586 u62 62) u126 126),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u24 Z1220 24),(R u109 (R u103 Z2410 103) 109),Z3868⟩,⟨⟨Z503,(R (R Z6749 u16 16) u80 80),Z503,Z503⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2614 113),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z7416 u16 16) u80 80),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u99 Z1848 99),(R Z2887 u104 104),(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,Z5443,Z159,Z159⟩,(R u93 Z1083 93),Z2260,Z3463⟩,⟨⟨Z340,(R (R Z5660 u60 60) u124 124),Z340,Z340⟩,(R u28 Z1321 28),Z2467,Z4768⟩,⟨⟨Z541,(R (R Z6861 u40 40) u104 104),Z541,Z541⟩,(R u29 Z1557 29),(R Z2676 u124 124),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨(R Z907 u17 17),(R (R Z7469 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,(R u103 (R u99 Z2015 99) 103),Z2982,(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨Z183,(R (R Z5492 u62 62) u126 126),Z183,Z183⟩,Z1146,(R Z2293 u124 124),Z3589⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5733,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u28 Z1370 28),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4802⟩,⟨⟨Z561,(R (R Z7013 u40 40) u104 104),Z561,Z561⟩,Z1604,(R Z2782 u126 126),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R Z958 u17 17),(R (R Z7742 u40 40) u104 104),(R Z958 u17 17),(R Z958 u17 17)⟩,Z2150,(R Z3046 u124 124),(R (R Z5266 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23146 ok23146)
