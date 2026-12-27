import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 819754099502661684) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922748) (lf 16846258284) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676909) (lf 1153029265336860720) (lf 15906676909) (lf 15906676909))) (node (node (lf 92919001325701) (lf 14362001443) (lf 92919001325701) (lf 92919001325701)) (node (lf 90673421238059478307602444) (lf 112161863598126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 909327) (lf 1130537659237564472) (lf 909327) (lf 909327)) (lf 16577650871)) (node (node (lf 10134659219) (lf 14227767312) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 16845438984) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 114358336749576) (lf 123709622509781) (lf 123709622509781)) (lf 3514795)) (node (node (lf 1253401) (lf 11275567132) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 1130511268139532302) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 101165136543766) (lf 7852597349) (lf 7852597349)) (lf 3375425))) (node (node (node (lf 1597587) (lf 963877532842246168) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 12886278208) (lf 127005338443943) (lf 127005338443943)) (node (lf 954875284410613892) (lf 1044925283906158628) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17248936173) (lf 9445831973799331790956) (lf 17248936173) (lf 17248936173))) (node (node (lf 42333143932939) (lf 864776894657298448) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 1144013269854912564) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 1044949473161969744) (lf 16309199059) (lf 16309199059)) (lf 16443580601)) (node (node (lf 99516071190675) (lf 9371657641756916432920) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 1130534357481406472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 8560172030501967134728) (lf 1728667) (lf 1728667)) (lf 3522833)) (node (node (lf 101715094462601) (lf 112160655638556) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 137998641790996) (lf 4362575925) (lf 4362575925)) (node (lf 16443547813) (lf 12348489776) (lf 16443547813) (lf 16443547813)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 105564391891008) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 6715425585324827770924) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 1130522264866586662) (lf 57729796874309) (lf 57729796874309)) (lf 7986913395)) (node (node (lf 918828892453707914) (lf 112161460944912) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737416622097) (lf 117659958689846) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307415701) (lf 1130538760896692312) (lf 119311307415701) (lf 119311307415701)) (lf 70927023792239)) (node (node (lf 7822230220957885309060) (lf 9371720692151699734552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 137998104920076) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 135249326424076) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 1279055281468375052) (lf 95668115193886) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592287) (lf 1130494776001740822) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 118761215164496) (lf 16577847527) (lf 16577847527)) (lf 3539297))) (node (node (node (lf 319495) (lf 107214061240366) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 116559775957036) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 138003205521456) (lf 59928551661581) (lf 59928551661581)) (lf 16443547829)) (node (node (lf 9346855575561) (lf 98960878764048) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 17046683720) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 6789032397843495747592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249067233)) (node (node (lf 100615582834823) (lf 7896125281440327368728) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526453) (lf 1107970729880502284) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 118756785979406) (lf 876647) (lf 876647)) (lf 3211569)) (node (node (lf 999903581552459918) (lf 9371954882630858309662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 16845668388) (lf 17114325167) (lf 17114325167)) (node (lf 15638241449) (lf 140753998184566) (lf 15638241449) (lf 15638241449)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 107212584452112) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 1008905283852566580) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 16510050422) (lf 1663171) (lf 1663171)) (node (lf 8523735147) (lf 8560226106682844512324) (lf 8523735147) (lf 8523735147))) (node (node (lf 756688309476966532) (lf 17047249022) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 972885282054144068) (lf 6510223437) (lf 6510223437)) (lf 16577896681)) (node (node (lf 14161207443) (lf 5829873772398985314328) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 137997836484616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 135249057988616) (lf 14564384921) (lf 14564384921)) (lf 3227913)) (node (node (lf 48929945346057) (lf 94568469331996) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056381) (lf 1130531059349127182) (lf 2056381) (lf 2056381)) (node (lf 7315693637) (lf 134150485868566) (lf 7315693637) (lf 7315693637)) (lf 3506497))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 1376328) (lf 100617059360903) (lf 100617059360903)) (node (lf 712777) (lf 1071946881670430756) (lf 712777) (lf 712777)) (lf 17248936145)) (node (node (lf 42334217805837) (lf 92369580179472) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 117659824472116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309182611) (lf 1071971070926241872) (lf 16309182611) (lf 16309182611)) (lf 17248755897)) (node (node (lf 86321931657349) (lf 819747501359153176) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 1130481581190922252) (lf 101717107859607) (lf 101717107859607)) (node (lf 794709) (lf 9445669789237164769288) (lf 794709) (lf 794709)) (lf 3375385)) (node (node (lf 119309428007049) (lf 139648446742556) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 936833944576983060) (lf 4094074909) (lf 4094074909)) (node (lf 7449944167) (lf 16509747248) (lf 7449944167) (lf 7449944167)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 1376419) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 98967589650476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 1130533259983028262) (lf 57729259970569) (lf 57729259970569)) (lf 16577880243)) (node (node (lf 25840603766799) (lf 783720896249823248) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 12885491776) (lf 1466419) (lf 1466419)) (node (lf 972894631594852500) (lf 1130533264412213352) (lf 972894631594852500) (lf 972894631594852500)) (lf 9445881521099734106334)) (node (node (lf 47832447000599) (lf 95667712540696) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937314840) (lf 1130511268005314572) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123710025179345) (lf 972854491231944716) (lf 123710025179345) (lf 123710025179345)) (lf 3326245)) (node (node (lf 846763051944411276) (lf 7084369466302363254814) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 1130511268676403222) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 140751448047696) (lf 1908841) (lf 1908841)) (lf 3178857))) (node (node (node (lf 10134610055) (lf 963877534855512118) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 8264952088618760306734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 138004547862576) (lf 112713566560397) (lf 112713566560397)) (lf 69826975260727)) (node (node (lf 44531361898505) (lf 918834384642424848) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 139651667968076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 8559955857719852957704) (lf 1777753) (lf 1777753)) (lf 2105537)) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288604825) (lf 698140415144149006) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925349) (lf 9445480641351349747726) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 1351843) (lf 819749701456150572) (lf 1351843) (lf 1351843)) (node (lf 70922862583857) (lf 2056240) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040943819) (lf 8707836070477622345764) (lf 16040943819) (lf 16040943819)) (lf 3342709)))) (node (node (node (node (lf 1597573) (lf 13086818320) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 918834390816620598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565911115726917) (lf 1130494776941264932) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16040943791) (lf 9445795923012080205892) (lf 16040943791) (lf 16040943791))) (node (node (lf 1197980591564357643) (lf 783709901133381648) (lf 1197980591564357643) (lf 1197980591564357643)) (node (lf 1062952877763674252) (lf 8264961099116549947444) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223377) (lf 1062957274601717828) (lf 6510223377) (lf 6510223377)) (lf 17249001657)) (node (node (lf 29139004465171) (lf 7526974227183351070744) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796967) (lf 936833943771676680) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272217) (lf 828737101985349640) (lf 15101272217) (lf 15101272217)) (lf 3457291)) (node (node (lf 48932092846101) (lf 98966515908636) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 1130534357884059662) (lf 2056383) (lf 2056383)) (node (lf 6778560549) (lf 9445669796933746163734) (lf 6778560549) (lf 6778560549)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 878301993499017246) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 1008923975550238806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 1153011674963247140) (lf 7047028805) (lf 7047028805)) (lf 17248886993)) (node (node (lf 112710479093899) (lf 86866250678288) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458745999) (lf 8265006136212335362102) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972254741) (lf 1107999867945271376) (lf 48933972254741) (lf 48933972254741)) (lf 1153056760913395896)) (node (node (lf 117110136316053) (lf 963862689435271192) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 1130485979237498892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696349) (lf 9445705818034183798792) (lf 696349) (lf 696349)) (lf 3375389)) (node (node (lf 7969822186296669536392) (lf 1008898686111711262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559197) (lf 1044920335634071572) (lf 12953559197) (lf 12953559197)) (node (lf 909415) (lf 118759604551736) (lf 909415) (lf 909415)) (lf 3178841))) (node (node (node (lf 1006706695) (lf 810742501865848876) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 918828887084433452) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 1130538757541249062) (lf 57730333745161) (lf 57730333745161)) (lf 64329148440629)) (node (node (lf 96217938911371) (lf 11543085072) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 1108013062084804712) (lf 1761367) (lf 1761367)) (lf 9408965512754617893054)) (node (node (lf 47832447049751) (lf 98966247473176) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 1130522263121756172) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564909264) (lf 82472901722126) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3326247)) (node (node (lf 157234323775510) (lf 8265006123018195828766) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953575607) (lf 1130522263792844822) (lf 12953575607) (lf 12953575607)) (node (lf 1621353597059760200) (lf 135254426697816) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309929))) (node (node (node (lf 40133852274697) (lf 112161125400648) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538393350181) (lf 8264961095818015064110) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 882806692436803640) (lf 130305886822541) (lf 130305886822541)) (lf 17114783987)) (node (node (lf 44533509398541) (lf 1008911876090232848) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 123159664394326) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348809) (lf 9445399573259522048008) (lf 53332287348809) (lf 53332287348809)) (lf 3187075)) (node (node (lf 118209782210711) (lf 7895918118056491204636) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084382990303170461848) (lf 738675560569667598) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1925351) (lf 7969930266636251168782) (lf 1925351) (lf 1925351)) (lf 3178809)) (node (node (lf 1351717) (lf 963864889532268588) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 16845930564) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639370194860933164) (lf 9445804913718660546598) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 1597456) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 105564391145536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565911115702276) (lf 1130504672546062372) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140203773485231) (lf 9445831958406169002064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624270987) (lf 918817891967762448) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 105565196386356) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750363153) (lf 1130537660042870852) (lf 53331750363153) (lf 53331750363153)) (lf 17248985321)) (node (node (lf 46732801155093) (lf 6420178589958019465240) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 1130531058946473992) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 7674674271766769500168) (lf 2056415) (lf 2056415)) (lf 3375377)) (node (node (lf 10330573028832560988168) (lf 105563585773596) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1400987) (lf 16845537300) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 140748495257636) (lf 16443613413) (lf 16443613413)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 107213927809068) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 783720897994670124) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416009) (lf 882796796832153638) (lf 5436416009) (lf 5436416009)) (lf 140753462198480)) (node (node (lf 112711552966797) (lf 95668786282512) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664260750) (lf 7896125297933001785398) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530389) (lf 1044953871208480856) (lf 119311307530389) (lf 119311307530389)) (lf 2089211)) (node (node (lf 117110136283269) (lf 6420241640352802766872) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1130493675819008012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 9445831918823750402056) (lf 15101321375) (lf 15101321375)) (lf 3440927)) (node (node (lf 1302683) (lf 774706002158518302) (lf 1302683) (lf 1302683)) (node (lf 864795044384964764) (lf 1130538756333289492) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843815) (lf 118760409858116) (lf 843815) (lf 843815)) (lf 3375457))) (node (node (node (lf 2617368583) (lf 918828892922937388) (lf 2617368583) (lf 2617368583)) (node (lf 3020251147) (lf 8265060173910305767468) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 138001863180336) (lf 1679437) (lf 1679437)) (lf 1675403389523623988)) (node (node (lf 95667109314694) (lf 963865983540641808) (lf 95667109314694) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 14227767368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667543) (lf 1130537662861443182) (lf 7986667543) (lf 7986667543)) (lf 211114890608704)) (node (node (lf 118207768879251) (lf 7527136356769936703512) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639145) (lf 1130533258238197772) (lf 12416639145) (lf 12416639145)) (node (lf 140752589619408) (lf 9529851918) (lf 140752589619408) (lf 140752589619408)) (lf 3457327)) (node (node (lf 122606218043535) (lf 112160789856286) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292335) (lf 1130534358420930582) (lf 12819292335) (lf 12819292335)) (node (lf 15638257833) (lf 135255768875116) (lf 15638257833) (lf 15638257833)) (lf 3260781))) (node (node (node (lf 9740205143286557491204) (lf 1597512) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 105564793733166) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 1130522266074546232) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114783959)) (node (node (lf 10035389090457605750796) (lf 589840) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973625493) (lf 1130480481410842632) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972287513) (lf 90169080578056) (lf 48933972287513) (lf 48933972287513)) (lf 3293443)) (node (node (lf 7896026205551489900690) (lf 864783497901375516) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516147) (lf 85221681004558) (lf 516147) (lf 516147)) (node (lf 1925315) (lf 135249863294996) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 10773348927599370608674) (lf 95668786495534) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806492703664571351088) (lf 16846094424) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906726093) (lf 1071957873766367280) (lf 15906726093) (lf 15906726093)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 864790095776448564) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441922744) (lf 15973179502) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906480301) (lf 1062968266563715120) (lf 15906480301) (lf 15906480301))) (node (node (lf 756688309476966532) (lf 14362894422) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125925) (lf 116559910174766) (lf 130303739125925) (lf 130303739125925)) (node (lf 183625824469006) (lf 1130538758749208632) (lf 183625824469006) (lf 183625824469006)) (lf 140204310192311)) (node (node (lf 12013707411) (lf 14362001424) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 738675560167014408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384981) (lf 118756383326216) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 13745439023113) (lf 6641602571436743295004) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 936833944174329870) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 118757322850326) (lf 7047258181) (lf 7047258181)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 783715955829489692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 112161460944968) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 1130531060825522212) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040960209)) (node (node (lf 24740957921293) (lf 85766739034128) (lf 24740957921293) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 112162266251316) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 1130531063778312272) (lf 14295916691) (lf 14295916691)) (lf 16443449529)) (node (node (lf 117108257235091) (lf 774711505085366296) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 1130537656016338952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 9445615746041636225032) (lf 2056395) (lf 2056395)) (lf 3277077)) (node (node (lf 119307280507017) (lf 116558702215196) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 1130504671472320532) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 13153894448) (lf 15369543845) (lf 15369543845)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 11275624520) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 810742495758942252) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1044926383417786406) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691)) (node (node (lf 7527046286980775231620) (lf 117659019165712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 123157516910646) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771093) (lf 1153040262265569368) (lf 134704738771093) (lf 134704738771093)) (lf 1720445434923499582)) (node (node (lf 1237015) (lf 6715398552731947221016) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 828747552983023628) (lf 35737953542169) (lf 35737953542169)) (node (lf 8657838169) (lf 140746884644876) (lf 8657838169) (lf 8657838169)) (lf 3227941)) (node (node (lf 86321998758028) (lf 9371729702649489375262) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523358271) (lf 85222217875478) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 127557308317776) (lf 16040911015) (lf 16040911015)) (lf 3162467))) (node (node (node (lf 9597689991) (lf 918829992434565166) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 127553751547952) (lf 114912724082885) (lf 114912724082885)) (lf 16443416757)) (node (node (lf 26939175854093) (lf 12080021520) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 116561923440716) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108004270019068054) (lf 9445363544462503018504) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17249067201)) (node (node (lf 118207768879239) (lf 112160387203096) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973658265) (lf 1130538755796418572) (lf 101716973658265) (lf 101716973658265)) (node (lf 942183) (lf 130851414065166) (lf 942183) (lf 942183)) (lf 3244337)) (node (node (lf 8191210140077751713934) (lf 139648580960286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 11141341222) (lf 17114325151) (lf 17114325151)) (node (lf 1908905) (lf 828752495148138532) (lf 1908905) (lf 1908905)) (lf 3195253)))) (node (node (node (node (lf 1138821) (lf 107212987154448) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 12080971828) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 16846340214) (lf 1728707) (lf 1728707)) (node (lf 8523735143) (lf 9445669822222513602628) (lf 8523735143) (lf 8523735143))) (node (node (lf 92369178402950) (lf 711652306021711888) (lf 92369178402950) (lf 92369178402950)) (node (lf 846771849111306380) (lf 819754093060210740) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448785) (lf 1130522266879852612) (lf 5436448785) (lf 5436448785)) (lf 16577896665)) (node (node (lf 7748434236364146507923) (lf 756690509505986584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1130504670667014152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 140746616209416) (lf 15101272277) (lf 15101272277)) (lf 3260681)) (node (node (lf 48932092846103) (lf 7895990175650529263644) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564851) (lf 1062934733740933134) (lf 1564851) (lf 1564851)) (node (lf 7315693605) (lf 135249997512726) (lf 7315693605) (lf 7315693605)) (lf 3522881))) (node (node (node (lf 2483101701) (lf 774708756708950046) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 139649252048968) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468229559387750406) (lf 1130534359360454692) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 17248919785)) (node (node (lf 80999653353768227677749252) (lf 774706000279355408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 123157382692916) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1130534362313244752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 15638143161)) (node (node (lf 99516339658901) (lf 864783497632940056) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 698139315498287116) (lf 135802102669479) (lf 135802102669479)) (node (lf 794701) (lf 8560262102494514708488) (lf 794701) (lf 794701)) (lf 3424537)) (node (node (lf 828746454143238280) (lf 783718704742776862) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094009373) (lf 1130517865612050452) (lf 4094009373) (lf 4094009373)) (node (lf 7986815079) (lf 17180917808) (lf 7986815079) (lf 7986815079)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 1597608) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468516) (lf 100067101294636) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 1071947981182058534) (lf 57730333810761) (lf 57730333810761)) (lf 16309182643)) (node (node (lf 2080514063) (lf 94562832187408) (lf 2080514063) (lf 2080514063)) (node (lf 3691421747) (lf 112163071557696) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109332) (lf 1071984265065775208) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9445881521099734106302)) (node (node (lf 30238650327059) (lf 9371729699350954491928) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719541) (lf 936833944040112140) (lf 106115288719541) (lf 106115288719541)) (node (lf 141302345490649) (lf 7674674273965792755724) (lf 141302345490649) (lf 141302345490649)) (lf 3162407)) (node (node (lf 1302559) (lf 7527091324072197799966) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 936833944711200790) (lf 4228243487) (lf 4228243487)) (node (lf 1621353597059760200) (lf 127557845188696) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 107215269199936) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 130852286480432) (lf 130306155323589) (lf 130306155323589)) (lf 69826975031351)) (node (node (lf 44533509398543) (lf 1008906378532012048) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 8707529810309797806088) (lf 53332287348821) (lf 53332287348821)) (lf 17248821441)) (node (node (lf 118209782145171) (lf 123155503644696) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526441) (lf 1130485979371716622) (lf 12953526441) (lf 12953526441)) (node (lf 1990885) (lf 828740400520232974) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 1368227) (lf 864785697729937452) (lf 1368227) (lf 1368227)) (node (lf 35738222010417) (lf 12349300792) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943787) (lf 9445705833427346587684) (lf 16040943787) (lf 16040943787)) (lf 3162487)))) (node (node (node (node (lf 1138823) (lf 112163272884240) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 963870387090407478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868503918762827780) (lf 90170355744804) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114718439) (lf 8560262142076933308496) (lf 17114718439) (lf 17114718439))) (node (node (lf 9597722763) (lf 819738698689216528) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 100067638165556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 1130533261996294212) (lf 53331750395977) (lf 53331750395977)) (lf 16577798361)) (node (node (lf 46731190509587) (lf 85772107743256) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 1130517864806744072) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638552) (lf 882780298319101960) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3195149)) (node (node (lf 48932092846089) (lf 7896026204447548293148) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 1130538755930636302) (lf 1466539) (lf 1466539)) (node (lf 15906709733) (lf 9445804904922567524374) (lf 15906709733) (lf 15906709733)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 963877533244899358) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 14362673238) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 91269867372582) (lf 4899512329) (lf 4899512329)) (lf 1153052362330144976)) (node (node (lf 95118293049477) (lf 10603446288) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780147877691534) (lf 105565330604086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433477) (lf 1130538760359821392) (lf 7852433477) (lf 7852433477)) (lf 1108019664322756792)) (node (node (lf 99516339626117) (lf 1008898685709058072) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 10403020812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 630813) (lf 9445777875628221857800) (lf 630813) (lf 630813)) (lf 3391773)) (node (node (lf 972878684850667656) (lf 11275583518) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 1130533258775068692) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 135252279214136) (lf 7449927719) (lf 7449927719)) (lf 3211609))) (node (node (node (lf 1543577607) (lf 878307491996762156) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 11543314476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 1153059504457252902) (lf 15772262603) (lf 15772262603)) (lf 1675403390463279156)) (node (node (lf 96217938911367) (lf 864786790262095888) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 9371954901322555981888) (lf 12282388627) (lf 12282388627)) (node (lf 7986683991) (lf 1071986464089030764) (lf 7986683991) (lf 7986683991)) (lf 2105473)) (node (node (lf 84023517546404981246148614) (lf 7527091320773662916632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719529) (lf 1044920335097200652) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709958062288) (lf 6789077437138304417806) (lf 123709958062288) (lf 123709958062288)) (lf 3375405)) (node (node (lf 157234323775502) (lf 105563719991326) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953575599) (lf 1044920335768289302) (lf 12953575599) (lf 12953575599)) (node (lf 197919140266056) (lf 140751984918616) (lf 197919140266056) (lf 197919140266056)) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 112163272884296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 100067235512366) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 1130511270958104632) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577880279)) (node (node (lf 44533509398537) (lf 12885426192) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 139652339056726) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348761) (lf 82472499068936) (lf 53332287348761) (lf 53332287348761)) (lf 3195139)) (node (node (lf 118209782145159) (lf 86871887822876) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 1130493675953225742) (lf 516157) (lf 516157)) (node (lf 1990887) (lf 8560262105793049591822) (lf 1990887) (lf 1990887)) (lf 3211577)) (node (node (lf 29140078338053) (lf 11544100908) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705601592) (lf 13959913552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429720636300764741676) (lf 936849882931986480) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 878288798956634136) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 918839888374759488) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 882795697320525860) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203773452463) (lf 9445795934007196483672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7453250302387237781643) (lf 963853888912556048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 954862082686779444) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206733) (lf 1130538759554515012) (lf 15101206733) (lf 15101206733)) (lf 17248985305)) (node (node (lf 46732801187861) (lf 711652308840333336) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1062934733338279944) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826971) (lf 7969822176946659196936) (lf 1826971) (lf 1826971)) (lf 3440913)) (node (node (lf 84122774184073) (lf 918820090991411228) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 1130493676355878932) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 118758396592166) (lf 15906676933) (lf 15906676933)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 95668787241006) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 7527055302971760164908) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047159881) (lf 1130511269750145062) (lf 7047159881) (lf 7047159881)) (lf 140753462165712)) (node (node (lf 774704907278172292) (lf 100066832859152) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 112162400469046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 1130531064315183192) (lf 134704470319301) (lf 134704470319301)) (lf 2056435)) (node (node (lf 7822122132367603810436) (lf 7084324427007554584600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 747682759690207244) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 78074720927756) (lf 17114587351) (lf 17114587351)) (lf 3473695)) (node (node (lf 1269907) (lf 94568603549726) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 16845553686) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 127556503011396) (lf 16040927463) (lf 16040927463)) (lf 3440993))) (node (node (node (lf 122887) (lf 918841537910636588) (lf 122887) (lf 122887)) (node (lf 7181017131) (lf 112161729380396) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162629) (lf 114359611818032) (lf 59928820162629) (lf 59928820162629)) (lf 16443662549)) (node (node (lf 95668115988618) (lf 1008901980485435408) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 14362001480) (lf 1482805) (lf 1482805)) (node (lf 1540295949653041174) (lf 1130538762373087342) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 2105599)) (node (node (lf 87421443301511) (lf 105563317338136) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 1071941932861472780) (lf 12416639129) (lf 12416639129)) (node (lf 843877) (lf 101164599672846) (lf 843877) (lf 843877)) (lf 3506479)) (node (node (lf 855771350710796430) (lf 116558836432926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 1130537656955863062) (lf 12819292319) (lf 12819292319)) (node (lf 15638257833) (lf 135255903092846) (lf 15638257833) (lf 15638257833)) (lf 3309933))) (node (node (node (lf 9740205143287027277830) (lf 13691805772) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90671650296583557193433100) (lf 963865983540854830) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062963875027648652) (lf 1130531062167699512) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114783927)) (node (node (lf 10035389090457605750792) (lf 139646433034256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025317) (lf 1130481580922486792) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287234073) (lf 9127198728) (lf 53332287234073) (lf 53332287234073)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 92369446305820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516139) (lf 137998239137806) (lf 516139) (lf 516139)) (node (lf 8929278100447367282850) (lf 140747421515796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473723)) (node (node (lf 10773348923200854310916) (lf 1008901985317683246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624304824) (lf 15570526312) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726061) (lf 1098979471933243440) (lf 15906726061) (lf 15906726061)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3211649) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 98967321378868) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 16846274670) (lf 140750441906360) (lf 140750441906360)) (node (lf 1067481769849749676) (lf 1153040260453302320) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83572078723204) (lf 15033720928) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915460010125) (lf 117659421818926) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 936856485035114564) (lf 1712209) (lf 1712209)) (lf 9372058511608756486326)) (node (node (lf 14161191059) (lf 15033171984) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1130493675550572552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764505) (lf 127552476479496) (lf 119311441764505) (lf 119311441764505)) (lf 3178761)) (node (node (lf 31337759301653) (lf 7527046286976412385308) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 1130522263255973902) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 129752439291926) (lf 7047258149) (lf 7047258149)) (lf 3440961))) (node (node (node (lf 1089541) (lf 878297595318222876) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 117659019165768) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 1062939682415673380) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17248936169)) (node (node (lf 42333143965709) (lf 1008892084880637968) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957880799342247591950) (lf 7896161325630509187124) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 1062963871671484496) (lf 16309215443) (lf 16309215443)) (lf 17248887001)) (node (node (lf 99516339626131) (lf 783718704340123672) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 1130538755527983112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 7969930263337716285448) (lf 1663131) (lf 1663131)) (lf 3162391)) (node (node (lf 101715094446217) (lf 117658213859356) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575901) (lf 882790749048438804) (lf 4362575901) (lf 4362575901)) (node (lf 9003074085041038983332) (lf 13959299120) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457359))) (node (node (node (lf 11074117765) (lf 13087604808) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 7527082324569524437036) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 1130531060959739942) (lf 57730333745221) (lf 57730333745221)) (lf 16443662515)) (node (node (lf 918828892453707908) (lf 1376272) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369121227842879504) (lf 139650191573046) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 134704470204565) (lf 1153059507812696152) (lf 134704470204565) (lf 134704470204565)) (lf 1720445434923434046)) (node (node (lf 30238650343447) (lf 783709902878392344) (lf 30238650343447) (lf 30238650343447)) (node (lf 1405154423445291032) (lf 1130504670935449612) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8657838161) (lf 7969732107153134878732) (lf 8657838161) (lf 8657838161)) (lf 3260709)) (node (node (lf 103364630364308) (lf 8264952079822667284510) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228309039) (lf 137998776008726) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 130855843250256) (lf 16577781927) (lf 16577781927)) (lf 3195235))) (node (node (node (lf 10134560903) (lf 918841538044854318) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 138004279394352) (lf 114912724082829) (lf 114912724082829)) (lf 1103514964915290292)) (node (node (lf 44531361898509) (lf 864791188308672528) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 117661435084876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568621101206) (lf 78074452492296) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 141304358772929)) (node (node (lf 118209782161559) (lf 9371864807339775852568) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622761) (lf 698139315632504846) (lf 12416622761) (lf 12416622761)) (node (lf 13060808272824844976162) (lf 135249460641806) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3391797)) (node (node (lf 303139) (lf 783720904437121068) (lf 303139) (lf 303139)) (node (lf 9371810785588483047582) (lf 16845684774) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449976939) (lf 972867685371478052) (lf 7449976939) (lf 7449976939)) (lf 3228021)))) (node (node (node (node (lf 1204357) (lf 107214061027344) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 864791195288076342) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 17181139072) (lf 1613893) (lf 1613893)) (node (lf 8523735087) (lf 9445705851019532632132) (lf 8523735087) (lf 8523735087))) (node (node (lf 92369178402948) (lf 92369177477136) (lf 92369178402948) (lf 92369178402948)) (node (lf 1062952877763674276) (lf 7527091336166825705524) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 1044942876092203076) (lf 6510223433) (lf 6510223433)) (lf 17249001705)) (node (node (lf 1220629) (lf 6715317487938654404632) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 882790748243132424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493337) (lf 7969732104954111623176) (lf 123709622493337) (lf 123709622493337)) (lf 3293449)) (node (node (lf 31337759285257) (lf 95667980976156) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 1130533258372415502) (lf 1564843) (lf 1564843)) (node (lf 7852564549) (lf 140747555733526) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 4630585349) (lf 878296495940796446) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 13691584588) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416069) (lf 1130537657895387172) (lf 5436416069) (lf 5436416069)) (lf 15906709713)) (node (node (lf 81000834017446539126980612) (lf 783713199668314128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 139650057355316) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 1098992668690514000) (lf 1744981) (lf 1744981)) (lf 1153056760913527000)) (node (node (lf 117108525703317) (lf 92369177870360) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 1130484879725854732) (lf 135801968320663) (lf 135801968320663)) (node (lf 794653) (lf 9002983960264349253640) (lf 794653) (lf 794653)) (lf 3473689)) (node (node (lf 972861642219094152) (lf 864783498035593246) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 972862741596012564) (lf 12953559221) (lf 12953559221)) (node (lf 860263) (lf 107764488110136) (lf 860263) (lf 860263)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 783720904101576748) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 8265006130714777223212) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 1130534359494672422) (lf 48933703852041) (lf 48933703852041)) (lf 9224480056519836713138)) (node (node (lf 3154255887) (lf 918828887084204048) (lf 3154255887) (lf 3154255887)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1130534363923857512) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881521099733975230)) (node (node (lf 47832446984211) (lf 7084360455804573614104) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107974313) (lf 1130517865075179532) (lf 101717107974313) (lf 101717107974313)) (node (lf 141302345490641) (lf 8707836057283482812428) (lf 141302345490641) (lf 141302345490641)) (lf 3211559)) (node (node (lf 1288063580368977934) (lf 8264961087021922041886) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341871) (lf 1130517865746268182) (lf 8523341871) (lf 8523341871)) (node (lf 197919140266084) (lf 129756868477016) (lf 197919140266084) (lf 197919140266084)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 7527091332868290822190) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 138004682096688) (lf 114912724033677) (lf 114912724033677)) (lf 13798732086116386390102)) (node (node (lf 26939175837705) (lf 12214255632) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740181) (lf 123159530176596) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603593) (lf 9002677715489687502856) (lf 48934106603593) (lf 48934106603593)) (lf 17248821441)) (node (node (lf 100615985488007) (lf 139648178307096) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526425) (lf 10403037198) (lf 12953526425) (lf 12953526425)) (node (lf 1876163) (lf 7969822180245194080270) (lf 1876163) (lf 1876163)) (lf 3473719)) (node (node (lf 1400995) (lf 94569274867756) (lf 1400995) (lf 1400995)) (node (lf 70922862534705) (lf 16845832248) (lf 70922862534705) (lf 70922862534705)) (node (lf 9224444023324234301610) (lf 9445669805729839185958) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 117660831105040) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1008906383364194358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512800755716) (lf 137999715532836) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16040911023) (lf 9445705857616602398800) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 864774695634010128) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 864790089333997620) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388905489) (lf 1071964473856475204) (lf 44535388905489) (lf 44535388905489)) (lf 16577798329)) (node (node (lf 29139004497941) (lf 756691609017630744) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 1130522262853320712) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 1044909887320358920) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 10330428896601853558792) (lf 100066027552796) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466523) (lf 1130485979774369812) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 114360215797796) (lf 15638241477) (lf 15638241477)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 15033761888) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973352521) (lf 137999849750566) (lf 5973352521) (lf 5973352521)) (lf 140753462198504)) (node (node (lf 112710479093893) (lf 1144001175226662928) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260774) (lf 12214403126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1153035864219058256) (lf 64327135043605) (lf 64327135043605)) (lf 1153056760108089528)) (node (node (lf 117108525670533) (lf 11275534360) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 16845471756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321431) (lf 9445795890026731372552) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 972878684850651272) (lf 6420241643651337650206) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 1130534358286712852) (lf 12685058205) (lf 12685058205)) (node (lf 974951) (lf 140749837434936) (lf 974951) (lf 974951)) (lf 3277145))) (node (node (node (lf 2617319431) (lf 94568939323436) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 1144008871808401452) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 138001057775664) (lf 13758980235) (lf 13758980235)) (lf 1675403390463148084)) (node (node (lf 783713206178758790) (lf 95662343831568) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 139650862661696) (lf 16308953267) (lf 16308953267)) (node (lf 5973401623) (lf 1130534364192292972) (lf 5973401623) (lf 5973401623)) (lf 70927023611969)) (node (node (lf 87421443301523) (lf 8264961083723387158552) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 1130531059214909452) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668568) (lf 9445408583757311688718) (lf 140752589668568) (lf 140752589668568)) (lf 3391789)) (node (node (lf 1288063580368977934) (lf 10603790366) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575583) (lf 1130531059885998102) (lf 12953575583) (lf 12953575583)) (node (lf 197919140249672) (lf 135255500439656) (lf 197919140249672) (lf 197919140249672)) (lf 3195245))) (node (node (node (lf 79791760533807327459983364) (lf 116561319460936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926672416805) (lf 7527136368864564609070) (lf 59926672416805) (lf 59926672416805)) (node (lf 936861435992506508) (lf 936849887965347896) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577880247)) (node (node (lf 10035244958226898321416) (lf 112155286896656) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 6789077433839769534472) (lf 48934106505241) (lf 48934106505241)) (lf 3219847)) (node (node (lf 6715326495144419672198) (lf 774711505353801756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499763) (lf 747682759824424974) (lf 499763) (lf 499763)) (node (lf 1892547) (lf 9445705821332718682126) (lf 1892547) (lf 1892547)) (lf 3277113)) (node (node (lf 55528894341157) (lf 819750800967778350) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664705601584) (lf 16846028880) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1639370194860736556) (lf 1044936275599491120) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 878301993096364056) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 954868685393788992) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 1130511269615927332) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144045712696983726) (lf 9445804941206451241048) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155085) (lf 10200743952) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 963869282075738164) (lf 61026184060943) (lf 61026184060943)) (node (lf 15034097868) (lf 972891879123910736) (lf 15034097868) (lf 15034097868)) (lf 17248985273)) (node (node (lf 83418980840614172431630340) (lf 7526983234382605828120) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 1130533257969762312) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 7674728314962298044424) (lf 1728715) (lf 1728715)) (lf 3457297)) (node (node (lf 101715094462613) (lf 10469572636) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 747682760227078164) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 135251071254566) (lf 15906676901) (lf 15906676901)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 98967322124340) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 8264925065921484406828) (lf 128105521160359) (lf 128105521160359)) (node (lf 5973286921) (lf 936839992360697894) (lf 5973286921) (lf 5973286921)) (lf 140753327947984)) (node (node (lf 918820095354028164) (lf 105564391079952) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737416622125) (lf 9371864823832450269238) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 1130533263338471512) (lf 117112149942421) (lf 117112149942421)) (lf 2056427)) (node (node (lf 7822230220957885309074) (lf 7527046284777389129752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 1130494775330652172) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 9395634188) (lf 14967038111) (lf 14967038111)) (lf 3490079)) (node (node (lf 1269899) (lf 7084333437505344225310) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 1130493676490096662) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 135253084520516) (lf 16577798375) (lf 16577798375)) (lf 3490145))) (node (node (node (lf 2617434119) (lf 13087637548) (lf 2617434119) (lf 2617434119)) (node (lf 3154468875) (lf 9371864818334892130348) (lf 3154468875) (lf 3154468875)) (node (lf 44535388872717) (lf 138002668585008) (lf 44535388872717) (lf 44535388872717)) (lf 16443662517)) (node (node (lf 95668115988614) (lf 11677319184) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339638464533) (lf 1144031961552699464) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568621101266) (lf 1130538762775740532) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 17249067233)) (node (node (lf 100615985504407) (lf 9371810764144247308312) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703145) (lf 1130534357749841932) (lf 106115288703145) (lf 106115288703145)) (node (lf 876645) (lf 107761669537806) (lf 876645) (lf 876645)) (lf 3522863)) (node (node (lf 999886538786652302) (lf 117658348077086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325175) (lf 1130538756467507222) (lf 17114325175) (lf 17114325175)) (node (lf 1908965) (lf 135256305746036) (lf 1908965) (lf 1908965)) (lf 3342701))) (node (node (node (lf 9740205143287027277828) (lf 963886881576763476) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 90673421184014633310388236) (lf 11677532206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 909393) (lf 1130533261190987832) (lf 909393) (lf 909393)) (lf 16577781975)) (node (node (lf 10035389090457605734408) (lf 1008918473160097808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915996881045) (lf 698139315229851656) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565960) (lf 101164197019656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3449251)) (node (node (lf 7896026205551489900678) (lf 918826693429919772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 417835) (lf 1130504671069667342) (lf 417835) (lf 417835)) (node (lf 1876069) (lf 9445705824631253565460) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 10773348927598900822020) (lf 11678318638) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 16846225512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307900154029) (lf 1107986671322202160) (lf 130307900154029) (lf 130307900154029)) (lf 3441023))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3244417) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 99517145063557) (lf 954862088324022324) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 16846323828) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 9445669815625443835960) (lf 1957999) (lf 1957999))) (node (node (lf 92368171745412) (lf 15033983072) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304812884133) (lf 123156980039726) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 1130517868833275972) (lf 5436448841) (lf 5436448841)) (lf 17249001717)) (node (node (lf 12013723795) (lf 17046683664) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 85221278351368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 134149546344456) (lf 15101272279) (lf 15101272279)) (lf 3211529)) (node (node (lf 31337759301641) (lf 7895981168451274506268) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 1044920335231418382) (lf 1548443) (lf 1548443)) (node (lf 7852630117) (lf 130851950936086) (lf 7852630117) (lf 7852630117)) (lf 3473729))) (node (node (node (lf 872488965) (lf 107212853280796) (lf 872488965) (lf 872488965)) (node (lf 127004935774343) (lf 123156577386568) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 1130533259848810532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040927441)) (node (node (lf 42334217707533) (lf 10469212176) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 116560312827956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1130533262801600592) (lf 14430134419) (lf 14430134419)) (lf 17248886969)) (node (node (lf 117110136283283) (lf 810740302104395800) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 698136016963354636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021966727823514) (lf 8560226073697495678984) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3326231)) (node (node (lf 119307280490633) (lf 123155772080156) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074925) (lf 1130511268542185492) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 14496235568) (lf 1892455) (lf 1892455)) (lf 3539279))) (node (node (node (lf 13221601413) (lf 123156577935456) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 7822230229749414133804) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 1062940781927301158) (lf 48933166948361) (lf 48933166948361)) (lf 16577880275)) (node (node (lf 1171471) (lf 139649252048912) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430800) (lf 918839882200711232) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1098997070630109380) (lf 1062977065811017832) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1720444884563640382)) (node (node (lf 47830836387863) (lf 7527055291976643887128) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405158271937331224) (lf 882790748511567884) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1585337444088873040) (lf 828739301008605196) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3309861)) (node (node (lf 103364630364300) (lf 98966650126366) (lf 103364630364300) (lf 103364630364300)) (node (lf 4228309023) (lf 1130504671606538262) (lf 4228309023) (lf 4228309023)) (node (lf 1108016365787996326) (lf 135253889826896) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 13087653934) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 139649520484396) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 129752774836272) (lf 130305886871749) (lf 130305886871749)) (lf 2023543)) (node (node (lf 26939175854089) (lf 100060390408208) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337380) (lf 123158993305676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 7969633025762309292040) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105569)) (node (node (lf 100615985488019) (lf 116558433779736) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 1130484879860072462) (lf 12416622745) (lf 12416622745)) (node (lf 1892581) (lf 140747018862606) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 319523) (lf 810742502201393196) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1269808) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 9445615761434799013924) (lf 16040960235) (lf 16040960235)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 10939334672) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 100066833006646) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 17181925504) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114718443) (lf 9445777908613570691140) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739467) (lf 774702701744422928) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7896026217641687826484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436416017) (lf 1130531062973005892) (lf 5436416017) (lf 5436416017)) (lf 17249001689)) (node (node (lf 15944596496403) (lf 7084252369413516525592) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 1130511267736879112) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 9445471630853560107016) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 48929945329673) (lf 8264952078723155656732) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 1071941932995690510) (lf 1564827) (lf 1564827)) (node (lf 7852564517) (lf 9445561710542689075222) (lf 7852564517) (lf 7852564517)) (lf 3178821))) (node (node (node (lf 1409392645) (lf 878297595452440606) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 14228455508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 1130538757407031332) (lf 5973286981) (lf 5973286981)) (lf 17248919761)) (node (node (lf 95118293049483) (lf 864777994168942608) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 7527136373262611120182) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 1130537660848177232) (lf 64327403610181) (lf 64327403610181)) (lf 1153056760913526968)) (node (node (lf 99516071190661) (lf 918826693161484312) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 698140415009931276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696397) (lf 9076770936559321677832) (lf 696397) (lf 696397)) (lf 3490073)) (node (node (lf 972878684850667668) (lf 92369580523550) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 1130522263658627092) (lf 12953559213) (lf 12953559213)) (node (lf 7047274535) (lf 114361557975096) (lf 7047274535) (lf 7047274535)) (lf 3539287))) (node (node (node (lf 1105927) (lf 878297596391964716) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 105564659515436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 1130537658029604902) (lf 57729796874249) (lf 57729796874249)) (lf 2007157)) (node (node (lf 3154370575) (lf 1008900880973791248) (lf 3154370575) (lf 3154370575)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070629994644) (lf 1099005862830047336) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 9445881521099197104318)) (node (node (lf 30238650327047) (lf 8264952076524132401176) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107974297) (lf 972862741059141644) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345441489) (lf 9445705820233207054348) (lf 141302345441489) (lf 141302345441489)) (lf 3309863)) (node (node (lf 157232243326990) (lf 100066161770526) (lf 157232243326990) (lf 157232243326990)) (node (lf 8523341855) (lf 972862741730230294) (lf 8523341855) (lf 8523341855)) (node (lf 1621353597059760200) (lf 130856380121176) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260777))) (node (node (node (lf 1122313) (lf 112155286896675) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 7896026214343152943150) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 138005084799024) (lf 130306155323533) (lf 130306155323533)) (lf 13798700558169410289718)) (node (node (lf 44531361882121) (lf 918839882200645648) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 139652204838996) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 9076464691784659927048) (lf 48934106603545) (lf 48934106603545)) (lf 3162371)) (node (node (lf 118208171532423) (lf 6715326497336932417564) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416524441) (lf 16845488142) (lf 12416524441) (lf 12416524441)) (node (lf 1876131) (lf 7969876223440722624526) (lf 1876131) (lf 1876131)) (lf 3522871)) (node (node (lf 1466531) (lf 918828893258481708) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 13154607172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941613) (lf 9445705834526858215462) (lf 1941613) (lf 1941613)) (lf 3342711)))) (node (node (node (node (lf 1335431) (lf 286736) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 12215189558) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266820) (lf 828752501791981604) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 17114718383) (lf 9445777915210640457808) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 83567715745808) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 8265006135112823734324) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 1130534361507938372) (lf 53331750395921) (lf 53331750395921)) (lf 16577667257)) (node (node (lf 46731190542357) (lf 6346391613663047041048) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 1044920334828765192) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 1152996279987863560) (lf 1827019) (lf 1827019)) (lf 3293453)) (node (node (lf 10330573028832560988180) (lf 8265006121918684200988) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056371) (lf 10403086356) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 135250937036836) (lf 15638241445) (lf 15638241445)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 94569275613228) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 17047027838) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047094345) (lf 1130504672680280102) (lf 7047094345) (lf 7047094345)) (lf 130857723298000)) (node (node (lf 112711552835717) (lf 94569274638352) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071952929991475342) (lf 1144014369366540342) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530437) (lf 1153059507275825232) (lf 119311307530437) (lf 119311307530437)) (lf 1153055660596461752)) (node (node (lf 117110136348821) (lf 1144006674530418712) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 738675560435449868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 9445804897225986129928) (lf 17114603743) (lf 17114603743)) (lf 3408159)) (node (node (lf 1286299) (lf 7084324430306089467934) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 1130537656821645332) (lf 12684992669) (lf 12684992669)) (node (lf 7986798631) (lf 114362363281476) (lf 7986798631) (lf 7986798631)) (lf 3318163))) (node (node (node (lf 73735) (lf 107213927022636) (lf 73735) (lf 73735)) (node (lf 3154485291) (lf 7822338316140471222316) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 107762541953072) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13724904574675183108148)) (node (node (lf 86871016292486) (lf 918829986595848208) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308920467) (lf 13690830920) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 1130537662727225452) (lf 65426915254295) (lf 65426915254295)) (lf 211114890608736)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107875993) (lf 1062934733606715404) (lf 101717107875993) (lf 101717107875993)) (node (lf 140752589668560) (lf 90169483231246) (lf 140752589668560) (lf 140752589668560)) (lf 3359023)) (node (node (lf 105014031999119) (lf 7896125284738862252062) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114341567) (lf 1130533258909286422) (lf 17114341567) (lf 17114341567)) (node (lf 1908967) (lf 140753058660456) (lf 1908967) (lf 1908967)) (lf 3244397))) (node (node (node (lf 9740205138888510980100) (lf 117660831105096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416781) (lf 8265006131814288850990) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963875027697804) (lf 1130517868027969592) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17114783975)) (node (node (lf 10035389073414974177288) (lf 117653516124176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 698134917183275016) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332377) (lf 7969669054559328321544) (lf 53332287332377) (lf 53332287332377)) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 810740302372831260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 1130494775464869902) (lf 499755) (lf 499755)) (node (lf 1990891) (lf 101165002326036) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 10773132750418740527108) (lf 864786797241565230) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806492703664705568816) (lf 14496784472) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1639370194458083372) (lf 1062950674377408560) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 107212584845336) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 1008911880922333248) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026937276964839618) (lf 1130522264732368932) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040960233) (lf 9445831962804215513176) (lf 16040960233) (lf 16040960233))) (node (node (lf 24740957888523) (lf 1143997876691730448) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049810471) (lf 12080185396) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 1130522267685158992) (lf 14430150867) (lf 14430150867)) (lf 16443580633)) (node (node (lf 86321931657363) (lf 86871619387416) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 1071941932593037320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 7969876220142187741192) (lf 2056403) (lf 2056403)) (lf 3490065)) (node (node (lf 119307280507029) (lf 8265060165114212745244) (lf 119307280507029) (lf 119307280507029)) (node (lf 9224227824150015983770) (lf 1130494775867523092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 140748629475366) (lf 16443547845) (lf 16443547845)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 100066833752118) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 95669054717996) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047028745) (lf 1130517866820010022) (lf 7047028745) (lf 7047028745)) (lf 1990771)) (node (node (lf 918828891447050372) (lf 11274878992) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365777) (lf 116560447045686) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704738771141) (lf 1130537661385048152) (lf 134704738771141) (lf 134704738771141)) (lf 2089087)) (node (node (lf 7822230218758660702340) (lf 94568200896536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 85221546786828) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114587295) (lf 114358605185036) (lf 17114587295) (lf 17114587295)) (lf 3178789)) (node (node (lf 1286173) (lf 8264925058224903012382) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 747682760361295894) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 140750642741316) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 188423) (lf 95668450951214) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 8265096202707324796972) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 118757658394672) (lf 59928820162573) (lf 59928820162573)) (lf 16443547861)) (node (node (lf 783713206178758790) (lf 1144009971319816208) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 15033172040) (lf 64325255864357) (lf 64325255864357)) (node (lf 999917878962176150) (lf 76974940848136) (lf 999917878962176150) (lf 999917878962176150)) (lf 17249067201)) (node (node (lf 118208171548823) (lf 10201137176) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 1098963530625744908) (lf 106115288703129) (lf 106115288703129)) (node (lf 942181) (lf 114358739402766) (lf 942181) (lf 942181)) (lf 3178801)) (node (node (lf 999903581552459926) (lf 123155906297886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 11007123492) (lf 12819226783) (lf 12819226783)) (node (lf 15638241449) (lf 140753863966836) (lf 15638241449) (lf 15638241449)) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 14228676692) (lf 92919001325703) (lf 92919001325703)) (node (lf 90673421238059478307651596) (lf 7822338317239982850094) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 663567) (lf 1130534360702631992) (lf 663567) (lf 663567)) (lf 16577781943)) (node (node (lf 1543675923) (lf 13690830864) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 10402988040) (lf 134702859460773) (lf 134702859460773)) (node (lf 12691760790363645214744) (lf 107761266884616) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3482023)) (node (node (lf 7896026205551422750854) (lf 954855490448949276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371881738282) (lf 882790748645785614) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7315726437) (lf 9445831925420820168724) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 1144009974139043886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 15838961772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676941) (lf 1044942872669356080) (lf 15906676941) (lf 15906676941)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p26713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fec3bb837e8bc317842bd4f7f87ae1b8c2004f6183ce3d823afc4d50b721d7c7bec3131ec53dee0d3803d01093de634083349eaf066c0444425880e10923afcf5708551d2e3af874a8e4b1fcc3924f778626086a7b7c4071edd0bb617b82ed073d01f60f3807c9eeb17942f94f73852e03627b8c31d1e863d8c7abcf570f3d3dbe023847108453db623485269de319c42bd47ef80ae16d23f5c77f0fdd1f163fa87c50ac908c60f582308b6f1fcc3f5407d8b6e3bc203dc07b000201f2195c32b04613dae01684169ed306747524f65880e3d923f6c267073d1e463f687909ecf00b42724f65809610927b1c1e70b72086a75ac5bf1d693ba60f3818706263ba403d4f61853208627afc29701bd16d62da84d308553d763e485ce9eb70f8c29f81de8fa71f4c3a84f3986260b847638f389eb3002400c859f097e10927abc7b70e9d3d5628b84729ea715fc2e845778b821a142bb861c9ea33b5c3e44f4f85360862272c58d095e105a271c4e30a2a13927a6c49f09c13d2e321859f0af53d2625884169e8f167c25f8eda9c8b101c7224f45863a3ce23e9c77f0fa617327a1c5b509b210aa7a0cf271e7f015c3e8870d80f20cde3db870c866b0cd41c583369e7b00ec7854ecb83ca3b2a79cc1e71e713cee006800902e93ce62d7805d04353cde123808a861b081c09c8309861a0e0c1844f35879e3cce3618f319c6e0742797c15f0a7a1382796c12d09953cae54c8f2987420e8c524417d946a1b5451b417982fa00540bc4eaf8cf63aba726c01b01623932793c5ad0ba13c9612b82a69e47168c10a4f21897a149a78fc09301753c761ec832e9e371b9c2ac4e419c820a9a78cc77f0fa507ee0f2803104f207ea78bc101027d1d262e881e504f200c43a44f1586d63c4e374808c9e2304dc1834f0f81260362786c09301a93c2e04980be9e13398c1cf864905b1396e0dc8e5b0a4d3c1e0f582338b8a08ca782c6eb0ab13c0e1b5808c9e030e3420047fd86461ff43b5c7f10ed5071e0db81c69dff0dac1fd4efd8a72154a77dc09301793be60de81b701793bde250864c8fc71fd43f14ef58126035a779c1ed04c2008a778c31504353bbe1e983fa9ddb005c2bd47e780c210aa3efc7df0fcd3bae0f585c30af53ba610d8ee78f161c12772c0770e831d043f6c7f50e0d1d8e3f687629dc7173c770c2191dbf1e2c3e4475f8fe61d7a3ccc7990fe61c1276ecc8105ba2eda76dc407008210921f8c3bf07e13b6639f8ed78fe61e62002c00501593b560f281fa9da701940424ed19136224c0a8888a9d9f160c22084149d9b1c543a14ecb85ba161401a81fc9d93160c22285d09d8f0d143a587f30ee13b1676280f101c6357a762cd3b01d634fa761c1010275031629f83e30d9d0306060800b0189391e1ed8e468d071ae429d86830d993b061e3814503a13afe1e580cf03a51bf63de87bf0f11077e0dc81de880b14dc35c86e507ae1b3a0a0c4db0dfa1ce209ec13d001a0502201c1e9007e168417d82410425023620283810805022e046800901153af602584208deb1c1c379c0070dea1bca22bc5e908ad3aee35c86710d9a1454326472b8fe21caa75cc3e10da13ade2ca841e9d6b07ac194823d04613ace2c281fa9d630d6c35a4eaf87ba1b2a756c4bb0a4d3aae2d485d29d530b541cf4ea78cc61aca3dace950ee51bde37b87b509fd3a96080817a8da31ae436847758fbe1dd2751c40703d201340114ea1893e149a74fce9b0ba13a7612f828a971f2e445c785269d373a543e54e998b46013421147958f6e1e5274bc7b31d2b1fd43a04e93867a249a748c1011d1f0124180813e8e931f4c0fd86fb8df61d2204dc1bd01353a0e3ef87b485e30bc42d086450cc91cd674187349d1b181c15c47ff8dfe1cea3d2c7ff0f493a2e35c82330b8617143684e8983d608ca743c10102e93a161db81c49d071fec3dc4e8184be0ae273fc3b1080139f624f84cc8f271e4c38ac7ed0e2939e60db8e788f471fec3d147238fbe1c8a3ebc7ed0fad39ee3018a64900f1fb440347ad8fea1e423d4c7fb0f511bfe37f87a48eab1fdc3aa47ab8f7e1eb237ec6fd0f5539e61d881c69cef1e543db87469ceb0ebc73046cb8d721b2a739c5d11ce31e443fa87ca9cdf06e40de80d69cdb097c15a4e6b827210742674e6986d20fea718c35f1c61399e1ba83229ccb02d40e34e6383da07bc1cf4e6184be0a4272fc063010e002c06b4e49877a3922399c6ff0e3a03e238fc7f70e651c063c480f90e021c7a72ec20107660a2a72dc10903bd1d963fb87649cb310242058526901f204440780229caf0b347294e55874a2672729c25f07660e7a728c3b502560fda727c0cf116139360e381c3076a04fa725c2a706fa0c8a724c2cb0645391e0dc815d03bd39162cf84248f871cfc3c5c7f30e9503760648d5881b7036c00980dc8e071c0c3c5475d8e061d72378c6f10f861592720ce410d891ffe3f087fe9c870a9c720c7ff0eb31f843ac47578ff61d5a71fc101004507860dc81e09c7b127c2654e3b8f0238e63fd87349c6f200439ec7bf0e791fe63fd87f89c6b0e0c1984e3386ba38c61d683fa9c5f0ecc1464e2d87ea38ae3fc87fb0f0138a60db80b907f30edc0e341c5836e04b40e243f7836e07121b9c3f906e60fda713c3c103a138961a083bd07ed388e2f683990a4d) (q (ReplayFast.packedGroup 6 0x15421e85b900f21e64215488b8b224042391c891019e222a388c597007e084218dc7b505be1c8a138c05101ce01ca136c101033e010c7f2414d80721ed473b84e48123079438387051d2a1e2c76b8ed51ec610ac138826d06360c640a6871101221bca71fc0691c7d415e079807aa0ab16e410c5053a02203b47725051866e01ea081c10305b13f760358fdc9d1f130c7474f8780d23e1c0bf504f805603b47729034a09b015c03c504b8b5e3f82824c077066e1f44793504787da023450c47918f2213926abc597009a355a7e0c4b51f814116016902aa087168c3f04ee180d63b82820c5af0ba13d2601484471e9140fe16e81f6a05f168c817503d8b1e0b8c039903b8e8207f280fc049203d3ebe2c88faea07314f40f0434987da0d2281bc047084140d62c29010a067168c0268426a0633e8c03d4fc79f4601da2f5c5ad087e00ac2c2902c84d317ac1344fa3866e3f1a74fc5850b523a7c8084f199e32009c0288fa2a05f0134212502d9e3201da08ec11d03f93aae19b87d11d5540ae2c19022a053164420a8ed508b209ac78550278b2a1f82812c04d1fed131602584c48fc3011c3f05023882e408629784149fef08e47fb4f4f8b663d3a80fc2430b2e407617c82128f6b0b7c3da501b8b2210523dac58f03f917b622985ec8e471ed41a2411d8e46047280cc06d1fed405e21b85cea02b068c7694e739ce61052809c06301263dca808c03104e63b52807c03705ba07f2806c03503f9017602e83130435402e2d082129d373a6c2ad4fff807210c47ff81fca0130b341ec8332a00f0ecc730500582b2042a801c245007e019c7fb50018b2e08427ffce950f963c9a7fec0390b223d2416e8ffb8f2e1bec0fe4ff99d3e1dfa7fbc5bf0b2e3fd6118822f0426395c1084ff38b46084a458c8f7112e051c4584ff18b4608423cecf9f09aa1bde37b879c9fdf01940d080829fdb161474f4feb9d963fa674a87cb0b991c8e39187449fcf01040434a1386760cd41898a129fcb130c09f4fe3876a0fda7f0c5850ba13ebe01c841703fa12b47d74edf8b5e3b7a7d0c0551f413f163c58f731ec6006c7e24f738b7201843c58f7304313f7e30186369fbb0abc2e18e889dc30abc7704fdb8f961eb42458ece9fa3160c7e84f9f80be3e7a7ecc5c5045d3f5e133857a9fab0f542004fd38cc6131a3c9c589011e00cc13b80ad0f2610527e8ce731ef93dde02e8f769f9f0f4c1ff4edf9dbe3e727e6c3e31f9714fc0f04fc98f923c9a7e3c7d10ab53b263d687cb1d913f16187817a9f87049c0854f7d80663df27e0c58d082d3efe0a4842a9f7b01047ddc59508453ee61d883f69f6f0b3c0854e45847e019c0434d578a1e10922eace451aad174e1ad83348ab717542ad85d29f6b14e40ee4fb381fe00bc04786f29c8b11fc6ca44c5898a39127d6c45501353b7e76f8f8e9f3b01647ce4f958b5e08627c7c5830b9d3df622e8ece9ee31adc32186b49e97166c2114f418a720782771c6eb01193b862e1822e9d67160c7934e8b8afe1732724c43f1e81388e2d78ee28ff716bc77047f78b5e174a3fac0551f1d1d7e030875e8fe707ac74547f18d7a388a3f0c4071f651f1e0368fac8f7f10ec7ca47bd80aa3d823dbc4071e951e7e0308f708f1b01847be477f83ca3aca0fcc1e503f107fe0f281fe83ef07940fb41fd83ca07f23bec33d1c9108660f382188edf1e343b747218f1a1c823bdc7bf0f791cbe3df872e8e1f1dfc38746f98f6e1be23bcc7b70f3d1c5e3db871681231f84048471d8fc21c723b3c7f10ecd1bbe3fb86ee8ed31fec3b447138fea1c4a003c7f3000d15963e3856486ff1df41bf47118ef60dfa377c77906fd02463888090800f1bbc00346f98df2001a79bc1a91e6d3d8e0308f628fdf10f43f74f2383d23c8a77bc6bb1ded07ee2c581fa88af102422b4ebd880e3af275bc4071d6d0fe60db83f8821706ec085464d8d761932134c1ed04d11b2635c86c88d9b1ae436646cf8d721b3a117c1eb045d070e0db81c2839306dc0e4421583d20852109c1e9042508460f48210845b07ac1164421880e1082213c407084d17b635e85ec85b307bc16c44ab881612aa0eec1b903b9078e0dc81e283b706e40ed4423880e108a20fc407083d3ad60368eb48d070f7434140c58d72031274cc4071d313ece23684229f63055401147eb888a1faa14ac6430d090a3e147838505293dbe2cd8f6e9caf0f6472b4fad82023eb27d7c2db027d3eb6196817a9dc3079c755829b1dc11c9e32084d9063a1c9a771c1e705363b8a7d5c17b003603622e5c5810b953e9629d8eb88fd700dc7648e711f491c9e0a9866f0fd61c9a7d4cedf0ba13e9e00580d8865707ac1954fa58b063d2210dc1e704353dde0f385af1eed3e8e0708076846701b40f5832d04653e86014818f00f13e7e26a842a9e9f079c7a74f9d8b5e3d827cdc0950a4d3e662c185a90b9d3e5e07680769f2b1604793432b8b8a0caa7c9ce711e4d3c663878f190b9d3d9678c870e8f231e4403c41a5834a3d92773cee700e512e625c8526868f0fb41a347d58fea1f527c8c0410b2a3b6c28780889f1f0c54763807c9f1b09dc2c484611ee93e2e3a582c49f13037c14b82c49f0f006c06f4f85834e3d9601e80888fd316547b247518ea2195c3bf87e89f071b847c0c5370aad3d962608f648eef) (ReplayFast.packedGroup 6 0x2cfc4338b8b056a07ac42e80229717219c0dd81bd109a2e2c4168cd3184a0a6c62381eb0046443c8858cc6905b21340de81b901be06ec0de885b03d6008c203882c971721340de81b916b62dd614e80df164d219e433910516ad2cfe150882b070e0e64148852503760e3c0de8479080e008c0f582b50ade216c426886717162d5a433c27304ee309242dc85b053a0a64625485b8a4a146c2908b7505362e3a2b7c1bd0372037a150c82b070e0e64148852503760e3c0de81b918ce2cfc6358c130ade09e423c8407004607ac15a8c33109a0a8406f8b7890570e1c1cc82910a4a06ec0de81b910ce319c59f8b07182609e42b78479080e008c0f5882b186607ec39f85b900c21e2c10c829701be033c5bc456f982609e40dd81bd10b6118462b8407004615bc2114b07967e319c1c38399052214940dd81bd03d23a8c2b6802308f2315c2308873086210cc6318245160d2e2e59d8b27166e0a6413a884c8adb06ec0de856c90cf2e2c1c38399052232940dd81bd21f209d413b8b3703d2219c0115113885a21ca433c2771cde2cec1cc838f05662c9c14c88668adb08440f4856d004543e61c38399052232945c590f90a4a11e47379112a22f0f041f9485b837606f442c885b0045445688a845f08b62d1a88acb4b08c23212889c39903760e3c0de81b90566213441680231056444c42c482d8372216c4169113819e2dfc2308b26a1f30e1c1cc8291037a06ec20380230ade2e2c6528525071e108c23b911722262cec73790f9222a2c9a88bc1bd03763a8c5ef511585322132889c1bd0376101c011856f084611640dc882b071e162c0fd87431d2a1f5c3e586271cde43e442680cf0be62e1c884c5610b992e2e1c383990522329429281bb037a2d5c6239109004607a42b78c25222a3244211847717161d3474a90352225445662381e9184a2d5c445873f0f162e2e0de81b90b7201845c55109870e0e641488ca5188e2d5c0de81b9080e324401985b900c2442461282730b223b5488a873ea213311c03085b9080e3244019856d037a06e41089109198e091458d80ed086601dc38291158f162e2e7b08b8aa213311c2038c91006610c42c191090f2a408a884c0610b7206f40dc874f1f3a2e2e10c8f5f1715329629281bb037a07ac01184070ada11e48848b57192200cc6528c25042208dc11c8b1b198e03b422480570b5a40b62c1902c994b101c648827310b61174652910f2227189c663510b880e32442c88273006620e411f8b1b0866442a887c407192210c442b51098a4a101c23c8b4304ea162c42d9109168e00e48878b53222316b42188ff8a21f1494203847904ea216c8848b4708b6189c5a55109880e00c4230845f190a4424886c6271919442e02b9052a21309d42c585ad220f3fa43bf4b438ada101c5a1827710b6118460d8211046e08e45868c8d087e215a5a1c1bb036e2d1c59b8589042208d411b823916862bdc5a9802d0892015c2d685cf0f961f443d68337082e01e42568181031a04ec595484f96b62d5c2bf838707320a4459f81bb071e06f459d82b50536213413a8b371d462d1c03084311c4521360dd81bd109e2134011510584ea2cda37bc4d30dee16d2881c21d06ae0942880c5f90bfe15ea87fc53d0d0205c427050fd877a0c7c1f990fb8ed61e122f4c6bd0bd2149a87cc1ed03d60aca0b7c16902de008a720c257019a390287bc53d02be077287ac53d02be077a720c2bf079a183472050f387b605b40ed50f1819612440e987358e6a151a877c54701f21c843e04281816a072213ec28106ee09f286dc50521b543b670484331a4d43ae10e82b68aa714d42838552a1d3142c2ac50e187460af487050e78b420852872c3e1057719e429d86cc856f0aec1c682b6a1c704b40e150cd876a4332870c25704fd437e10e8334a1bb1b8486cc61721b1436e09684c8a1b30f8436750d78c1a0a9a86ac6e70aa9390e3068e430d8d0da61b48f12a1a70f4c1d8836d0dd60ffa85fc36d217d07561e7866b03a90d7e1d6835f07fd43461e786c4a19f14dc2aa50cd825607223aec2a70eba120a865c1050c8e12aa864c32900da3a1a0eac1510d8e38dc0ea4f818dca3e02746c0c71d19431e3ad82a6a18b0d841ff50c38cf61b323adc73d0eb53e0e24d8f82a183087415a50bf87620ffa85ac485216942f636d86171d5d42ee2f18252a17314442aa50b78a22156285ac5350aad42ce1148f1ca16318042fd857aa15f0f0c361506d8dd241b23d5c7ab09b542b633c84dca1570b3418350a98dfe120a853c51708ed42962cd84248447088c19750a38262132a850c3f907ee010c057811f0045427e3b58738a13b167c211509b8c2e0f8415a806b05714266251810aa12f0db41fd509584020c12849c3af20d1424624f84dea11f1ba4843508d86da3b8a845c131060d422603f8252a10f0db404650858ffe120a841c3d106aa0fea840c5391c8d41fe1e8835507fd41f61e786c320f738dc0e950798c1a1b1283bc6c50f4a120a83ac393051941ce1eb86e5080141c6375906ca0df04dc1fb506d86c20232835c5350a0e1552834c3d30801419e33586c2a0cb1bac830506385961dda830c50b0aa9143628685548ebb1d743d347ab8f56200282fc4cb098e012c7a5505d86aa023282dc1430cce0cca82cc21d05653f9638e873a8f33))) (q (q (ReplayFast.packedGroup 6 0x30a2379cbe7000e2bdc623861f013d104e23e8c9c822732545bf8ee11871043e5f38c47000e2bdc04f847d0a4a146c290861f08fe39bc5c7409f8a4a06ec0db81bd16a62c5c6508027174a10e402b8709021e09cc61081e91d4611d4646899b10de21cc04f802300922ec4089870700ed044e3d686f30226104a087cb53162e32845d2870900ae10e401380770e0e1c4c4c1810e8e13015c21c8027037606f40dc845d191a3a8c610827300ee1c243b1847f1f122e1a64ec61f16b5324630f800698e3012c5d44c679752063463a4c4b80aa3b9c7a74c4795ee12c45fd4c33856a15ba614c027005a2d1a5d6c43317dd2cfe2c89052963f3b340564b0d86a20c1a581c02b004e2cda57bc00715ee188c59f8b03086e2c42581c43f167d2bde59f843f161a2f9c57b8b1f160616a42c28fe920692c3659f81bb037a3a8c21f843116192dd62408b7e967f2f9c57f8b75174a2eb459f85eb1b2a11fc7378b70967f2e940dd81bd1d462cfc642847f1cde2dfa612c5ad1fa12eb65d281bb037a2e742d680571d462d1c016902c974b03cc0768b4a96eb2bfc5f38b7501da2cca5bac0070c462dd45ce802700ae17ac03b8eab18512e7659b85eb80ae17aa5bac0070c4606ec0de8ea3173a2d1c5ad802d16ea3e625cec1bd03763a8c5ce8c95167f16b459f4b9d837a06ec75185a917de2cfe0138b3e97172c7c23e8b1096f301847114b758fa20cdc5954b579d3640d25a1c05708552cae02b80769637179c7754b078b06161462b804d182529762d585d094af082c1454a3b8b362616235842290cf11047e8474b80ae1d260c980788b6712045bc44b18c5a001a206cc5b08fe2de2150c2dd062a280208dc74100e5001e5f3800717fd0286029818300e5001e150838707320a442d980070236219c2908041007a13242928479014209dc3a4846114ae12c42068bac896312c45fb4749808209dc3a58c890e92321488a80f111991d26886858b0b5a10ec3a44983811e038c056440d8a4a1034217847914a1219e0038afe82370e1c1cc8291054216cc0038aff014201045f78525008211e401e827708c2046c230852508f229442188b1b1761046e528811b105710c45fd411b808200fc01e869f036e26141c383950a420c2c2668a450236295a050c0250a4a2bdc020803f007a11e45a38867166e02845a9882b0c4e445434f8b2b168e14845a784c90962295a415cb2b166e2d1c1c383950a422d7c18584cd105502862c49110800f2ccc150802501da028400380ab021f39bc5c340ab80ae15fc21f9048800f015c0768277004a023c4c18a3b191a01340258c21176207940fd873f0e861d1c0038715066e02ac0878072947703b42198792930715fc21f85ad1e31028607682770b660a84012838707320a4429281b7072a28ec0f881e50b16404439f8747066e2974583847700ae414c039843308723214656804b06162ea41718983148a02840878006960f189c2d94a5d94ba189c0768277070e0e64148852508ee233257ec439087a327252ec02514ba012c22f84590b1640443a383371d6e12fc3138ba9193a063c21e904c947716cc13b82a1070e0e6414881bb037a28ec57e8b071d462c6e292847914ba296a583c27700de0e1c1cc82910a4209243508b0708b2118460d86ab0096132c75b4b078c4e149423b8a5a95fb09dc2d9838707320a442928afd0c4e11dc6ca845f13dd2bf613b85b3070e0e641488525037606f4751847913de29763139114947703b413b838707320a4445b82390b6603b413b862714751e4e230879294770e1c1cc82910a4a11dc6ca845f119920b63ed8795082920ae25a82e3148d1d8674a87608e971d2c026804116051d2e586803f183516ce1cc838f0b66178673782b88b6716cc5ef85e10b66300c43381fb0e861d8c41581bd0372037c5b645e18e960a842d98c0310ce146c29285210fe2009459b8af70b163b5439f878b105a178459d884f80aa3d3a2f0c5e5166e162c0128ed51d2a1f2c39f81e5001e00444278b530b7e16c4378863f0bc1213e2d4843f0b9d20b61c38399052206f40dc8b7513c91d2e59985250542010423c838707320a442d98c0310ce06f40dc874b03f61d0c3eb87631f1a20ac06a8b7e90570a7407182c48e9701040de81b91836118451d829d01aa2dc22d9cc030a4a06f40dd8ea308f20a8401f838707320a442d9882b037a06e413b874b08c228ec41680df10b520b651d851b071e08bc2e286d10c1a29723a5c277161a1d2c61c822f0b7e323421f89ec8e970a6c4f245b3809200fc0de81bb1d460094103882b04ee20b45868ba501da213c61c829b0b660154162874b0431213e0de81bb1d4608d411c8c71191a06342d4843f1e7e3d4a416c277036e11842c48f8d1476261452287db05361e5420a841902362e7457e823908922ec2415c1bd0372037c2408b2685430e1c1cc82910a4a06ec1c781bd10560a840f481f11d4615b4583802308f220b458d827716862d6c5a38b3b109e0ad414d8b53048a2bdc21988609637149423c8399036e0e3c5ab8cd319222c6c15a8c47053621940548824963716c4019823704722c6c66380ed08662cfe02b902c905b2ffc1c38399052214940de81bb05423a8c23c81e900462c1c0f8882b071e2d0c15a882c854320ac1c38399052206ec1c781bd0542) (ReplayFast.packedGroup 6 0x2ffc13582890efe304a321c1b7037a190a3cfcbff036e06f43218bff036e06f43cf80bd10c202ec22c847118b609ac1448c571d9e304c3cb88658df61dfa3cfc1b7008e011462b8c130f3e011c62b85ad17fe11bc62d8fdb1f1d1e7e060826b0efe1d1c3ca902a8ec311bc2388c848c870094016802b18ae304c23882890185172e43285cb000e0e641c7806b056a23d22e5cbff0bce001c432806900d6013c004809f0f3e1d844c282971146001c027886500d601a44458b531676266c2d68f950c861e2c5af87c90b95222e003804f013e009c03b87050f16001c432806b009e2fec7ca8be28ec3001c432806b002e006404f806f17fe06dc880857b0b3a1804464824d0ec225ec4f680a914451e7e2e08bff1336009c4f8888b18862f4c3cf8cd093e310fc7e3499b96a62cbc59d8b61087e1e7a4c2c86511eb06e406d486590ca2ffc47a8027164e120423f8b5b0c462d2a47ac007087e013c04f8fc69197160c20a47bd8b721ef2432cb8710ca2ffa464c0070012228e21f888b911610e4650488b887e10cc51d8c8c90df11ac74c486b987a0a645c14865890211fc66586231941218e022859d05120842430c46f1df1217e004803b000d215e003840d80c6103208ec58f05c60472429c6ab060d21361cc8387036e06f405e80c1008a0a32422c03b010d20ae7728ed4904b0be426548239c760fca407c5250a3614845c1847d171d1d8e27a8147179d1d865ce8b52858b40d43b082c48ebf0a6c7c58f4e8adb0cbc18989f4822710f43af410f831213543cc409f800e2f9c59980e301da2db40318afe800f001c2b68603000e027c08782c702262f9c0dd838f037a1d8c0f4859d007e091410a8023101e38cc258886b0586215a407c2c7037606f4258880e8ec7001c04f810f058e2fbc5f3856d166611640198bdf04e6222c3a18715130615ba379c0390b2221bc445456f9cde2db22b6c10f000e0e1c1cc809f0ada00fc1458623058e044c5f3838f1666300c2b782b5047e12c4379456f807e2f7c139856f16da038c14e88c88de72fec5998bdf1d3e300a209c6f30862104a379cc8d087632222b6c007021e18b459981bd03761d8c0118007013e043c163811317ce0e1c1c788230c4618bc412823b046e0ff4379856d04e6308460b8c3108620fb443546f38de6214a412c399036e0e3c15a856f10b6209442680a910c9208e0de81bb0ec6008c003809f021e0b1c0898be707320e1c1c7828b046e20ac4118623056a32542b78b749057188c1cc838f056a332c2b78481170d208e1cc838f0c460ad42b7885b086221823b1c007013e043c1638be707320e1c0db838f03d207ac14586230c5a0ad42b7885b109a217c41188630ada02a42188b52858f166c020898482270b1c5f38399070e044c0f4828b106e15b4218884282270e1c1cc809f0ec600fc145811317ce21145998bef04e620ac4f64845807e2f7a3b1c1bb037a008c0898845096320ac5f74413885e32e2163cbfb022712c4087c0071072044c087861f1941043e04f82c703d6104c0898c85037606f4451810f007e008c2188844821f044c5a58be7058e20e44518ee11706038c2e1822f052e027c0038d95206a1d0c3b1810e9147027c16381eb0826044c642858316962f9c11b8d9520223a543e5881388623aca089c09f058e07ac2098be71666044c11f823710263234610845d006609cc2c88ed5085a21be73b8414902710dc6128b5718350cae7f69034822721bc21b82c71072181c04f81eb0826085c195847f02250cae0de81bb058e07ac195802317ce2ccc0788525013e104c23a845d10250cae5f3886f058e027c0f5841310723b845998399070e00fc14588a31efa1e5c37d90350655228e01f856d13d921be00382c71072187c770847f170d21462168a508adb15b45a3483997e611f46014709822e2e5a379cc0d07da2faa2f0cb870532310a209c1bb037a101c0208022858f0b1c5f9847f16d90cae23f8b70858f0cac1c38399058e0a2c5f9809f17ce001c29284130bc2324437984750e1210dc2168c8c8e1303c40db88f5114602a446546f3837606f402080230de621541398bde8de70e1c1ca8437086a42946108cb9097e13041398ccf17620c2c17188508bc30e641c78c3288272cec59b85e108262d4a2f0c5b900c206f40dc843720961f243c58f5f04310cae737832a8adb09cc60d432b8732001c292840708ea2fcc5f3838f05660cac2b6885b0c3e17846218c390b5a219a2f0c5b905322dfc2168fd1170d15b6432845d08fe2dfa195c47f164d0b1e5f981bd03763a8c2928475013e2ccc0de81bb03d200fc0118ea317de1174889410f8c420b141638cb504d609cc1f68d9518ea00fc120856c813f0e641c781bd0372311c08786f31952027c15a80df09022e0a04fcc47021e2c4402b870917ce2e945a58af7013e0e640dd8387037a07ac2f0828b1b2a09cc195823d18ea20e44378023080e32142198b3e90df015c437804b0866321241ccc751752319c08dc11b207d0cae6ca827303d606ec28d8521037a20e4011899b1d6a0cac2738bcb196213644f8499b9b2a09cc02b8387072a31d44378afd0d3e32b4182887385be279a437c27300ee414c38385911d2a321481f8c708bc32f9c6238af7013e16fc3798399071e08e42f0822e8e1306ec0de8b031d46)) (q (ReplayFast.packedGroup 6 0x6347244ec5860a0c1c02482108e5f1cbc3c44ebb85a2197475d4eb98cf23e9275bc2cf00453aae33086ae9d370ecc7298e6305a215ea740cebf0796431a18cc2a30632073273bc125004539be15a8e650571399e7318fd7073d27361e083bd139928f616082c3147929c61df8a709ccb01ac1184e4f838e0fdc0218f0a9c9b3b1469e8da501ca3562538c3bd14e138ce0778d3c9c470f847404cd38d7214fc1f181e1195a398c00f80970af63346168839e999f03240e94c2198420c2a665c2630af5331e06d8d591973033406589be9963208c7604cad83be078403480d8995338ec1f74427808e109a652c53f07c623240ef81e10cf201a47d54ca1803605ea4fdc2c113f5191e323857a993b032c0e94c9585d60e7a648c1370391323675c861b0af5322605380f8990b098c2f64c758e060fca638c3b701720a42635c0c703c1319e06481450399186630c85ec98c7185c31a4c5f8e060fd262dc0cd054d315e1da906e988f05440e84c43876604dc61ec0b9039130e609884ce98670d046d04c318412094a614cbeb056930962bd8c1b04560cc2610c3930525306e33a867f0af5305e3ab878098272fac31a4c03876a07225ffc7210f4d2fee1d9820d17ef097c1464beb8c2218542bd4be3806a40f2193c431064d2f7e2d78f528e9301543a4474b887a1d2a5e9c5911ffd2f3e2d69016979708e480c4bc388823b7a5dfc0551dd12ec60058e4c961b198c5864ba9893e436a050c02901411e4e0718792974b009c8264b9d876642525cbc4511f412e3e01a903e971701647b04b87830a3ce25c1c3c920cd22c628788b096ff00e480d4b7580c241525b8c4471ecd2db601b8fc096d306748644b6580be3d0a5b0c1b71cc92d7e1d881c4851316741444b5b809a3fc2388c2450e212d5e0268f2296a70f3c71c87f9168e0744333814309c12d461f0861b044239b2286c5390a192d3e74c8f6f05152d2e09a81c8961b0b3409b8b0c968f0f3c3614b3f843a3c7259dc6750cfe440259bc53707ba1b32599c49b0aa12cbe1d182c307dd2cae1db90a0964f097c1db828b051a02cc0578023043e092c124861f00c60ada58bcb070af61aec1688e52960f088430a8e6c960705147134afd8cf60cca57bc61714f71b6c06249f196a22d3c2934141828207424cdc1d31fca03ea4c2c14703a125ee279854691eb399c1f748d98a721bb42ab48d587b24162464c53f07c61b32458c5151117198c851486b84020a32432c3b306ca080483a909490c30f8430b86ca90bf1b3436483bb0c0e42140e9485b8cee3bc242bc3e30a7e031436686131de10c461be83bd07de0c4415147638c1a29ea144c04505120852233c4670a4d0de62cc8b1a864f00b42c18e490b5a160c793802d0f961f243d68ed7082e13bc5a14325864e0de4192476180aa3e522f0c7ad1d2a3eba2e5c05f03161bda2d9c067047e3e422b7c0390b22105a292c0650202066c0bd4521837606f42e541e79f520862012c02503ce2bfa209cbef085e2fda0f3c1e717fe0e6428d838f0a421494003809f00ce018c03282b309be15bc2d985e118c62f0c62f841309aa23da2f0c1e70a4a001c04f838f00ce0e6403182b30b6615bc28d852100ca137c5ff81b90bc2104c3b088bf00fe22c23b0cbbf05322da2209c413058e10dc42b45b38a36148403284df0372235445c88d9115a01fc3b188908adf1494003851b0a42079c03284df17fe187c2d9800700c60e3c03383990566027c42d88d508522362292cbff10be1492206c591007221aa1cac085010e06a412541e7804a2bfc1ca81e717e611fc2b741e780c62db44648395081a0e3c033839900c60acc032804f10be2ffc0db81bd0372079c258809f01d63dbc05d80bd1116321413584591b2a160c3b041e797fe10c421b8c85187a2f2c2cd8edb1ede079c7ce84c116961d347d98ba88963393c46a439590be0e545ff8399071e0b1c4308865000e019c03182b311ea12c45f348f580c62db2258c06709622f8c14c88d491930e545fd488b836e06f414480ba8ec300e43b0486b9f820b8c7fd485790d6316a407c0390b223b522d9cc6b00c616ca1cac5d717fe187c3168025072a001c292803b17150e565ff8009072a14960db81bd0176180c05e439597fe187c1c785250c5a00941cc809f15fe018c03382b3072a215c23a885b11aa235c407848719510e5600b800900320e542908f471e964404349864c901f06e406d8481101d2196430809e907301ac77a479f80323bb23b0c4151cee3b52386c643031a1c343a3402597fe00943b0862d10711d86012861f17fd190e2c8900e804b009421f8bfa8b9707a40228022804b00945fd446f81ce01da012c5cb17fe11bc3218025005a00ac3b0847117dd1d860db81bd01860a247b78c1a8c872ffc0db81bd0c861e7c05e886101761d8413582890f2e21946ca476188b2232c3b0479f81e61e7c3838b2a8f3f1eb43cf902b17dd1e7e7b78bfe8c872ffc004804700860114445864308b21e7c3d688cb0ec2306c451c0f30bd5222e0228043001209ac3cf8e950efe2f7a3cfc057037606e4383879b00ee01e407381810b5a10ac2688e6f02ee2d940c18b688c8706dc060446f97fe06dc0de80570f3e190c03b8707066e1eb474a87d1111611bc0618b071e4d11be22c846f08e2316c7678c569117) (ReplayFast.packedGroup 6 0x403628a81de9fff00ec04145d98bb215ea7fdc03b01091cb638e872c9e6303240a38d549e331b7c1ff4f07879e2e0c0a88f3085df0bbc1cf4eab859a19ec1984bfb80ca05ea1bcc37915a20d845fd4dfd80760a2a6fdc6670d8d17d612f82b31cda031c30385f503a537e6006817a9bef0f541fd4df58a7e3c626f1c06704612fee1bc8ad10dd20de4593c08d15a12c5e129824b00ce3c1a2face3721a1088e0b68222871719ec46443798bea06dc1d9837904be22144438653146a080414685fb162e0e2c1b28b27024a0c0a329c60117f517c6059828a86f317d41d9826b04fa0b6c4b58885110e2a1c1608a3504020d942f18f6104a6019c1bc83411d562b0a1bccde31bea16140fc87430e8a3a543eb87df0f9617342b085630b4e16ac2d485f10ca63a246fe8df91bee37ec33a837894bf183452f4fa18d0205c41994f89828a0c8a772c14303bd3aae1668225173a0c0c32e8133024a42c4779828c9cd7123c07d4a5f819a0aa2435c2cd1f42395c35d8a5e8beb21ac2fa4e23877a0d041f945f58bea0b0454345f58bea21ae12f89a70a6621aa669c1490cd60c922fac5f518670d9451a45f58bea0ecc61982cd19a622144438fa11c4608045ce8f61044a1974858857b04c60a32711cdab0d7e05f2669c5f507861b4c4d38a87074a0fd43c087f920f130ce13e896b17cf30cc56145f58bea1b4c57a8cd317ce388a669c6d319a6331a725c933068228522fac5f51dca2bd23f9c53f07c61fca633c96b150e277c6338ac2991b0b3c080830298b70d0456145f595ea1b6c2fa86db19a517de29f80c51192077c0f086070cce050c0638e4a8beb036c65c8d668abb17dc2ae85f484fb394413e4a5f859a395c1ec86bd184920161bb83ee84fb09f41668c5b06ce201451a821d167e178c0cd8250900b316c13e8805134e0f641668367110e2214299853115ce2bb4331850f099e0c2418384cb1cd6106c108838509420874614427d98b6201413e89a707861afc7558a3514be0e041c28367202e178c44388850a622bb4331850f09963a9c24f84a119193aae7fd89a694bf29941618367074a297c12a8a3506ce405c2f18887110a14c457686630a1e0c1c26586b307160b4424f8c8d8d0a2fac11082b498b709f44028a87146a178c62d83c3134e3ffc3698367191a3aac5768f7d8cc604c41844eab8a62269a646c36705fe1adc2878ff098b70f0c4d38a6504ae0b0c1b383a51ff6297e0518a5f04f607c413f830894bf1d4c3bb82c90a620c1c3318aec9163170434248059efa269a36bc201051d09fe3318ff084fb09fc1b38af507c209f4166867b0662087451a431988522b7a13ece5115860ef413f8af5134e0e9418c8a65058609f439b8c9d15ee277a13eca650146221c44283670e3e1d5452f85330a622b9c57686631162143c26784cb0612168c25081f104fa09ec2f782550c32216c646431984fe2bd471186db15e909fe1b3827f059a2bd454383dd0cf60b041df83330662057410b89df01923d0c39d8e390eb21e0415182a906ee181c1fa86d31d5d09fe62d8a7115ea2b0c75583b5025629947c48a8704ae0e8c1608af505b61b6c18c8f110e321d4c3c089df07ea032436b88051d2a03d413f827b0056162c0fe4f89813a0722755c367146a08042f18f6121123e243098e8898b729c457a8ac3134e2a1c7558fff0da62a1c5328257134e028c16083a515ea0b6c36b88051d2a0c643988753038209fc13d858b20190c665438a6504ae1d5c18c89df018a181c62d50178cc208241844fff94ca095c05182c1074a0d9c1fa87830a621c7c3aa8aed14be09ec3318fae9efb14cc57385310c062bb451a866310c93aae51a86db06ce3ffc7be85e31d553ffe443888510ae3ffa807c603051d3ffe54382c1198d215e062860f10ad3fee0988ff18a622bb27f6c0cb0e653f6e0518d3c9cbb081c1844a5f821a04c40e085310146297a711c25f1f52185c7d5909b1cba388a435c3b315ce28d4301886a8633032418c4c1794ca316c60b8b2e98b72a1c62d8a649e230f8c29f8f10835b018c03481ac98eb31d44014fd78bc618ea7b3c0cb1ecd3f4616183f51f971e0471c8c9c9f830f0464e4fb3968e416c0e84fb18bc618d27d7c1f1061107be0f78eb69f57097c1f0861710c239bc2e28e6c9f53185c0624e8da1a23a340e94be797d22f9c72b4fa58d7a098c1cf4fa1876608343308304863338e43ab83190eed056e0ad8fb09f2b018c0434f918db6359a7c7c6db1d5d1cce399873a9f17055484c4f898db6178c31a863b0c0612727bec5e304023d848448f069ecf123c4cd4f618bc6080412543218a0a127c796429f86fa0a7c1904f5f83760b3c7294ecf81a63b3a7a5cded1b220c4c703428182660a027a1c0c90796074a79fc0db1ab13c4679c90cc99a703141f1853f1e22334a79cc1e1012632b2669c6130c1e0ecc1f1853f037207846568cd301260a4e1d98601041a0a4a791c06d045d3c7629f8e469e330e7c788c1e1012e32b277cc1250266008a778ce3b03993bb671d83f49dd32d6c2674ee7876a3c42772c6db10c219dc30b8eaf15ee0f8412f8e231cde426c72ecef51cb91fce3f9806b1f95316e12b8c5a994b232433d8ca49dbf0e4c1c283991ccd3b6e1c9838506093b3e06880229cb7077c72d817a9d9b0b443264e498052)))) (q (q (q (ReplayFast.packedGroup 6 0x33ec0708d58a2ef06840ef46498016002406b40d58036005406a46479cb2191c29342d98c920b62619c2cb078e30ca8aec0cd22b945d608081daa2db04a48b651738cc6422a8b8c16300c606ca61ec3b718792d2e1db80b31695430e1e490c2a2df03244cd4ccf879a333a7a6c53d1e990aa61ec82a8832b06540e842e987420ba28b6c0b503852cfe1698b3ea2d705740d747f18bd21fc2826d04d07dd458e3399162a2d319cc25284dca2cf193c35651658ce619f485851638cfa44028b0c7390ed63e228afc257057e419a377c257074e1bba7eac3b11fa931c63018c709f130b2c19f8f88a2bb1834899515b8ace16746334b3f86b22cfa8acc33f05d13cce1ec821d079e2cfc799833099530cf46545157840a0a3a3bec33d0ef94556102824a8bb3177c2ec515386de45462f18250a29f006c00a80d8a24f19e4893514d867e0c8a831c3c520c5452e38e905a8c97192c25382d8a2931b4c8495147879e3f2a8a2c3cf1961450e16a8330a28308741ec85f485cf0b2c173513f843a0f6473646c587861b12254c4a90c991ff61e490c30cd605243fe513d8d1e44f287ec2cb21f90a5635a82950d6d44f634d864ca1fb0cf487e513b8d760b5c1cf42e5867e0b9204bc097052144e619e8ac2a26f080c0408252a26b07a40f5824aa12f0f5484b51338916120a898c203016e0a3a6bbc13d022e35da897c0d903c544b601d80bc9cd30f54734512b875e3bfa885c149221544a61698332a24f140c7a6512587aa448e1d7840085e70bcc3c05121828e065a380c70106e5447e1ac8330a1cf092c8738250a23b0f441a983fca2370e0c19951198da63c0a889d11311a944563038634a2270e4c59f51118dc60232887c6db071537ee6fd86b4855b0ef45974269855a09a2886c3530119439e01f90e6a2170f2433587fd170544161e78c9ca1f708a41594ef7851a0114746c59704250dee16a865b1ded0bce71c835c855338e43fc82f307263a32152c2a906f60a9287cc68102ca40b23bec77d21f60fba86bc65f0d6d427e1de83f29d1b0f3c7464c47878e311a805c49f1e5d3fce2de86849bf301347f94c3382a20c8c84f81d08ecf1d9c39c4c298cbe15ea5f3c291051a01148054659808a010c181465581d233ea2afc6590abe195205fc51d1bf202fa442c30700920c1241cc2b910720ad228ec013001202fa1bcc3cf03a10d761e781d2844730cc111427d88f214742664223a1ae2b441bc8a650586221c442822306ba0f7c13e8a35059a30a213ed0d715a209f44b5837914ca0b0c5f3509b81a601940ed435d86ba2b444ef83c106f2299416183a321360cec86dcfcb07dd426e111909b07b20b341ae8ad106f229941618887110a28d4614c21d066219fc33a85e317d2092c1048edf1851426e1ae8ad104fa25ac4ef83c106f2299416183a315860d0484d435da1ae0d7451a509b87de426c3c04e4b9c96287a86bc223075a3bba7d6c26501623eb2866c3bd07dd42ce30380c7056d05b60b690b2841f04cc10783088d8b31d436241ed83da07ac15a431fa13e0c7a83dd0d1079e41ea864c221056d430e33586c6a1470b34330865d18491fb635e87eca13738e47d9416782da059c011506f9cee01b41594fb3878e3272668c6bb19a13e860218045061139de15c82b30b8608c272ec3e31e7109a604b8268844730cc1114281876a0a026face2b198f0e8c1fa4c5b8e721cac0cb4c1798ae0ed40db8e5116c22ec462d4223982e1b6c1114c5b9cee3f8a60bc2230da60de45438a651c822bd2593c3db1f4129c63318e5c85e70f3c71c87f91f6509ee1ee90c284470234593827d04460de43a9827b05e603143038cc714e225ac62d8c16998f06dc1da86b907c60b346fa4a3d8606168418342f3811a0de43a98cc684472bd41118a8706f202343a983cd14ca095c0668e430cce1abc2f18a3484472bd454383cd04f6315c1bc808d0ea628f4532909b076a06dc442888715a225ac8378bb116c20fdc1798125004639043068c17068205f41118ac2a0df095c1bc875315ce419e1e680cd0c1a3ebe245875c84470f6c1114a3d93be0de40468a8720de09ec53280c9076a333c51e809d038d28f612b87530e6e1cec3aa871d0eb203e415384850c0e18e42f790e115a11d4e51e875314ed32262458c889cbb04dc86341958e721cac0ca4cb990021b1a633c24b04a6019c7444a4d9fca03d23a9c2c1057e293213dc27b134d09fe0978e5c84f709fc1bc8a6520ce428c51e8a8704ae09ec3ab8e3904fa0efc7d78af519720a9c1518607042e29ec4ef8c67039a0f743a94faf86f2299412b827b0eae42623a9c14320550eae034817484f70eac398875303823ebc13d50c78a0638f27d7c10d1f5d428e7898ad0a1431e8c241435f8dc60d7a13fc27f134d32e60638fcd1971426e13e8ad0a1330f3406690d6a12b0f2c71c81d28deb1bd403c50898bc618f283ac5090d6941be1e583cd13c13c661eb8f18a0cf299405189a6a0b7122c82cc0cd01f141563eb87cca09b38ec667504b80c6019c15949fb93f6287a105c3b3041637f21ffc3d507fd3cce33381431e65412628b80af0135406e80d8738a07f175c35a4ecd894a19cc32e8ecca07b367c18a8db4a05b142427145f5879e17d2815c2cd065d406e3958198a033077c03481e08107020c7ff803d0391) (ReplayFast.packedGroup 6 0x1cf465c46478dfa427a31fc6030c710d7e1f1835e8bcb0514760833f18b5145e0168589082d07fe01a858f03fd133e13a8740868b1e7426a856309fe195c3f187b282a7019401e8f568007178c001409f9d8e3d8a002c00500e5000e34686932216000c04f804b00820d143448695009a0c2402384cf0c5a0a3c0a985171a7234d468b82df04ea279a28bc43d00ae387c7028d7d1a9e03b45f144cf899e10f421c8e14899f34c421a8d28868b0d14698819119e10d160c9818d1af9054e687843d1bd5027e349868d02a6000c1a2803b0c5a00fc14786890d2a00f41848693099e442c346809f0a2e179416e82df1afd179650389e704ea384228bce05085e38021a2c6930d1a0d12001c68d0d2616f434485dd00060d142038425084612b422c8517086a10f469c8d29204e28ec3138ce31a6a345c69b82770b0e17942f987d90fba1f7c37d90111a1e07a4746821105b60ecc32b82910c7e332a28bc3451a623314661843900ae38548138a3b0c4e353c70d8e051c3a09dc07688b70ebe12041478def1aea01ac8124345868a34c42198e0c868b10bc21e8d2280071a4c34680031ba60ade2178dbe82a7054c706842d1c29054e21a908a813f379c6f5405f907e210419e883c80071a34001805f086a409c6e4405f8d261a346e940038d1a1a4c2de85dd0846000c6a7805f013e101c70282b71bde01840a9861f0c063874388875f04e637aa0a9c68d0d2638542ee8423080e11dc28b84531666054a15bc1eb00ce378c7ec867516762fac31c41538bba16f424684291462211c339857a813f0b1c72286271c0a386c6f78e1d04ee01843af405f9f2a35d40718e048007177421184250b7a1a5434486930d1a10d402f80031c8a3f9c0458f95002e3724163862708c6027c15b81530262084c046828f115a36aa0a9c4cb218e145428f84a10c8e17b41c9838d065e1b3c342405f80ca3f9a001d10b0d2a16f434688c31b22062c26a8003061e378c7a540038d1a1a2434a85dd1ad2364470c910b00be32d465b83450ee61dc474a878b0e4a1e340a98ded0006400c3da8d949ad30b6c1098e069187442c3468e450c4e3e546b488c31b2612046aa48c389aa230a6b4cdf1090235a2461c31311861a0445d519580c602127cbc0271f2d45e60158076a277015403b47e78b721f9a885c68d0d2a36d2416c461006620b47c6508b885e382a710c27503f1154628a85509c2338447104e079b2a386416f8e069c23386c2578e109bcf10bc6f34e3d8a0238f2782c5111e0941e6165910a85e70bcc1b95029859a0d3c8454fc587be14fc7e681df02aa3b3a7c5c4f10a8d3df61f086ca9ec3033c8424dff887e37fa755c3511d552ec61b28f608e9700ac3a54b0d836e2ec213fc36304fd0ffe1d883fe8247048c7c5461984ce1862254c3cd20f10e661da8b0c85af0b5c2544387873200942f783870521024603080909b3701a47e24a13807240a2393c14314250c2e030872683df0ed477c81ef061506ee0dd913a9a77131418148298a5a20a268ac3671ef9288e0908a2299cf0f044c24cdfa2f2337c67280ed1a7523de0238422884f11c4213489b9136225c27988f68cab19546cd8ce501e6357a45ec8bd1a2a03cc6734dff886637fa8c9c2d1227922be3309192884322bc2105193841a169268ac8bd1ae1344e68a84311a25462e0cf8ec29f433e8477d489b89f6226a815c52b1459401629688a69c6714b44ce4c91876a3242167c4a3059d369e038819894ff14ac2948a7e90ff14a443f489b89e2226a511c4a71b4d124e2498a23117d23be74c841f1d7a167c18448cd919a23ba68cc595084933862948acc89d713ac4b384f315d513ae27b84eb12d122be02688ae81e3338468880f11a3127de71989f69f870ed40f78307060a07a477c4e6383d2398a167c2cf1f853ade29689809b4f0b3c80249b785f226da6cdc65501ce03ac68049a18a5a14ac4d0483b8a5623fa41bc83b057a20da4d1c52d0a52268a5e1cda71b82366c6e58d61178636e2731c1eb049129d61e58a749c27384c21f8d248187003c0614d3f8b36107a213c59b084d337e07380e319bd30861d283a3131103866108e631a7e03846804e6381ca03a466f4c95807e021a610cd5f1a7603bc67246559ab219546d248c185ea3252249c49909262302457c3b3008e012c61048ab915622ba719ce331a7e03b46804e3381e203cc66f4de587260e1418549f79b4a38cc67d48d780d201ac81548cd91ae0af446648b98a562762456c8ad117126de74c82fb099d26d62958aca935b398c75b839e917b039c0758d24915f26dc4de82bf115d22e64fb88bd13d522b68c588b8915322a44d682c1135522ae45689b5058222aa456c2bd058622b26a4cd4904f237928c8c02701da02aa511c497144522f615f88bca31f14ac2948ae2a31b0b0449251858ef6151a45cd1851171462e16182c113c946261d188d0a30f0b0416189389943004c6505185857a22da614c65b185127861e183c113c12d4e24f8b52a30705841148334a3033f2c5975161828a355289cc12d03913c261e391608e1b00b4386474180f21d0476a43ab8b3a085206ac0d50755287e1348f0894132854504833d143d405e89c8aaa8be30d9480b4203840617c28bfc0b322fb04a40e4517b87c60e2c15d817a8efb0ef43be51799a7a)) (q (ReplayFast.packedGroup 6 0x10c418b833b0626027c1c4839717a2069c5e4431387120e5c6208c3b034f069c19c409f8626027a18bc389072e0c5c0d481a718e60ce67a38306862f147c65a8751205e100c412430b85f60e44031851900ca019c113839b0a3e0acc1858bfd0b7a16ec2738367062e31b42408b7a862f0e441cb8339062e2f642408b6a862f0c5c5bb8b7d09662e4a18bc4c3186e314462684d9062e0a7453744c3890231fc66d84b389b21c9a222cbd5188a0e441cb856d18f50c2e1c8839b05f6018c03382b30032089c35e86bb03d215ec2cb820d18ca38c44564301991e10b465142fb844e3252144c289085e10b464f4289990e10d464542278616089c580426d88fa2c842e186bd0d7211fc30e82af15f5089e11382fb04722ff2113c43f0ab60a2417d826d0b0e1714113822504421af435d85a3080e3bac5f4843f0b5a1f2476b8b4309a21f4419b844506021fbc605444588fa3012180c0570986009c01484b30286111403d818102f60c040809043175511160738445166a2fe4821819f175512ce2598b6316ca2cc2259c4b316ca410c65944c380f201dc0c0818d030e03b40738301088a12ce8218bcc888b32840bd80d902022d9a180cb2d1d4a2cc2144c2fb04da1af435d85a3080e3bac026823518aa31fc23e8c77208628ec5a2919118f909b621f805705f608d4259826d18aa31cc6408289040e0804409802d0f961f443d68337119601dc22c80ed01ce2d147858b7c84db10fc136802d10261f2c3d684de8513168435d8665095a204c738844484db12cc64c826d0302064c0c6818719162e9c5e484c31d2109b62598c99087e16b402b828904da2d0a144c7a10ef21c3c3e88079174a3d4c0148b4919262e9c180828884db13442598c9905f610fc02b85c117921a2c64d87ef19161ecc5a4855b0fa20cdc03c8029174e0c0413647b3887e3e8c5d2468b8d761ae42e2832d0d09170626a8b6519161a2c64d44b397e212cc21f904489bf111429788ca8967160421f8f9285f72f941858b01116e0bec3c587c9087e230a222c58308923daa17dc8b7087e22dc22284b305f61ecc3fb42fb805a0bea259c8b709be17043d984b3180d1ece02a88b709be2fa43e883371f2e1f247a78f9d0ec20a5c5c08b4901261ecc7a28bc900d23dca3d9cc970d7a1ae44238c9a896722dc26f85c10f961eb43f184b31ed517063f1904085f7160c35d82fb0b42199425684171ce2410226fcbe900aa22dc2d784451e9e253426f8cab01e6170417d82f919b22ed42c080290b9e3d9489d45c180aa3d3c7ce8b910b5e086c7d18f9700f62d741448cd517be1f2476b87e702922f6403480550512024c66a8ea317be04043e88bb5066e00a403b44df916e156c45b84450b5e015410d8f9d129a161c2e08761052e3e8c5188f451f2e0c3c3e48ed70fce264c2688365116e11141218a8f09be2ca43d9883c951f2f443d98b3089bf090c1858519072201a47c38f6909be3ce44fb44df80ee00a426f8baf0f670a243d94a3180aa3e5c1878b9319662d8c079807700f600a40c08bb905f20a246ec8bdf0f923b5c3f384d102922f740348ea4929b01547a788c30fa20cdc7cb894d088a0e6c1c4862320860a441b28b5693271f9c26885af1f3e2e5c3f78bdd17722e4c0348f68929b168c3f08b5c9187156c45bc44504862ff23d9c6a90c791d7e076875e8aef04040cf817a89bf009c0148b2c888b0c2c8a8441588c21052197ccbb087e2c52185c237048215dc45b8b7f065e0c2a1fec4451916110464f432f87fa0e5c1c8832f0d76146435c851f0b5a137c65a86850b821d4421d8437188220fc3d989928ea310ec63c43fd8ea2161c817875109823d1c21b8a3107120e5c18385c10b5a0e44347850f07fa17343e4878b129a315461b8c7f11863d3a4a6c993186a2f045cf8c4f18a6061417083ed1299264e030878d178a3d3c5ec47518b5a10c45e48c3b18e63ddc3c587c90d161f8c2e6430b96fe22dc2bb8241046e32dc66185190a3e139c01f8389072e168c81784231e8e12b42608307042a30f41858c8318a22f745dc8b8719b90c2e1c48397060e16b41c8832f0ea230dc5e38ba319020c7426c80ff06162a3c08a89928ea31d445e08b9f189e0c5c26c82e1151d1d4618a8ce317b62e542c082e10c821d447b14ce389b20c545604445888a112c6434ccb8b0217325bfc57716fe22da662c67d09b9330e2188bf0997310dc2188c86996f16b465a843b086e310463c8cc1107e01843d9807c96ff2dfc5c24cb5886210ec6454b8588762fe25bfc03f202928c62bf85810fc632bc1638cd6916f09145fe45779462091445b878b046e31146328ed70d7201845ba8f630fce3d3c14b830f170a13442bb8ccc946316b445b8be914622dfc5c28ed70f163d3c10d830f0d761ae465a86850b82301265ac4d108552e161208bed116e1e2c03e8c0a96ff08dc5f24a31846e01845f248c380c230da45bc2450f92156c5fe48478b8218722c3c6bd0d7607a420385a30af510462c384af08b6104241fccbd058e327a41ecc4118c23e745c247e38b06160464c47dd80ce08ec04347d980c2079a3d9c57f0fa51dce13a8ed48ee3016414c81e68e8314bc5bf472584ea3512388c067007e08dc04346fd8daa42ba37dc6e906c23f3a349c5bb0b8609320f3c5af03cd1a261e68ebf0c1a) (ReplayFast.packedGroup 6 0x4ec010887509661c2440f44138aea221c58084b5103215d420988869033123c43c45758aea13a4580457588ea21b42ba8819078620a442e82c3198e1e243bd8547093221e2414c87b165220a25d6c7f90951218e1d08862965b38e43fc8e27165a1bf2431c34307e5212e29b86c882ef212c0bb88628e6b0f3c4c284f30e69281e3dc854688eb1ba423a4977879e2612444c4fb21e1220e00c801101090ffe37483fe90fb0f5c36548639b8a12046af484b82ee11f423f8d62905b162441648218dd23f5240dc3cd0c1a033483b4407813e365413a8c5c86730e6c410413b880e0ce440d8e5880432c0401080110a22142c09d48358d560232419c6e70aad05de0bb8887103b2c0428388790852220a408c50b1601104e209881082ef05dc43d47c387621b4c83445798dd2211a0bac175106915d60ba888888eb3c0c425440984260a320bbc84b02ea05dc88c883482ef20cc22c81750af215d4204840702ee1f0c23984750c42382c70b881d0b5a160c4348d9510c639cc0168d29046e18746f682970fb11f0e41986290f8520c64188d228f871f0c43c4877875e39a2434c583007239ca41ac8890daa21b2419c48d10f120c62188d32905f0efc1fa4821813e0a3240ec4071c1610c470b481b880e2eb240ac09f07360e24146480b8e66074a404cce71c76445a3e1c4070f8636fa15bc3d7056d136621f8d1c856f1b7c85f417582ea25dc26c82b70a1e14a443e42b7856e21da26cc42910f105de20484070c4e187c23941759782008400c801f02ea2efc0bb80d7106a205426c880b1036202441780cd101b0b046ac48098db6185c4308eaf0d2e20c41a08a071b0113665df801f0032035c0ba802102ee20340a3815110122074065867b09b23592406cd510902032c0678d870c2e203240acbbf003e006406b8bc102ea00840bb8821102a20cc24880cb078235440e98a070e7621a437f8f8f0c0e120a41ac175056e21dc0ba8bbf106a0adc010801902ee007c06b8bc909e6207a5e4cd831ac2051c0658808978f143c58049778a1225da0bac6db02e92dee1f08b7a975b2eb457f4bc587c60aea5e0c86d0dc60f5c73f8bc106d63ada5e0d11110d92efe36d80210032007c29f8af707c645ec897487b8a5621ea5dac1190bc92eae1d88f7e974f0f741aa867b223641fa5cfc6950c792e5e1d686e307ae43125cac3cb22dd2e4604f8ff48817198c2878c3882eb0aec1f180210032102c36d86830a7619e40ba84e696531024203860316512dfe15e8b7d84ae033c7404b7b8c2e0ae25b5c3ad06c237da1a5c3ad06952d9e1f190f495fb0b341ee8afc968b0f8c656434b859a0d2c1834b3187aa43123e1c7c30862375a596c1430cce138a594c0b908f12c861ee8eaa961f09141094b01856e21e24a6c0cb1aa10ade15b894d0dd2421c00c80111e060222537c3d520710ade43682b70da629bc21a8b0f16421f0c5804b2194de10ec58782b7080e18c46dd4b0f885e29ba15bc2b7129a00640088086856f29bc4a682b7048e10bc203843b1b750ade5878a6f080e0ada587ca6f161e101c2178dac961f0fb4203842f1b452c06203843b086a3822537c84b0bc629ba57dc275101d2a3e1ef90f494df101c6dc84311b9528ee1d78f7e946309cc6a64a07828a052441949778a7625da4a6c407129a264e21e842f19fd253620388279b7210cc68146478a123cba2a6c6470a8d152e23e8dda896706dc4134413880e12cc2a6854b082610b425a454d886210b43e18bfc8a9725342598409081615344c9854b0a4d264e21687c30f411536204840b0a9a149a4a6c4b3132610bc25a8dd2896712cc2038bf11b7e2fbc21a894d1b711f0e5038019002210cc2178a311ba6342c001869f0d5637846ef80871b6a091411f8d991b3e40f401c8f630f861ed2518ca07085e1a943188dc0940f101c6df86311b6d264e203842d1b7d25fe1d686fa896b12d45f98bf5129a37224bbc40b215912ce4bb84b3080e15345f88bef1cb125de2038db6929b152c72c454f875a100225ac54f181a153c2a48c0f1cb112ce2038dbe883312d420c44498892160c25944cf8b16133a493c5ab0fd5232e08c811512fd230e5038977022e249a0d2c0670349214e0298852916f1e2c76b8fbf043520ae02b802b1055214e015818700f121067318840908f0ec483445558a721552412cdff1a251bce22e86f28067162401947a18f42372c21b8dc08fef28943f1c4d509a6362a3d9c47f1ac91dce2c587728f4310d421d8dc28f3b16e421c80f3177d105e01c84168ef3171435946f79f3e2f1a2e0c1930ded16f682a855c8b0f0c5c265456d88fa3332292c47d18d90c7618e8c0a882310443d687cb1ea5139676484e4882b170c30e4033806610520c5c18b0f39137e18784d10a49130e0be8a2089671f2c3d6802d088b40847b5422780ae00a40c68078813f027c1138a28862f012480e430b980a12045b7409f861611141138df9205e027c18b87e9160210f45fc4445813e0ce6580843317e10c5e1c483970a3e198c42984ca86170c2c5fe4313887e10c4587430b813e0bee21f8b00853310dc21f8b12813f089c04f8df9007e3a3417d806300ca019c0458bf107220e6c1598431085e31945c48c4519760a640d48444834f175c2bd409f844e022c17d818105b60194033830b0876))) (q (q (ReplayFast.packedGroup 6 0x2ff40d48c0f013e0e241cb801d01871a64182401d981e06a45fe80df0d4a019434c851f003a16540208425058a132a00ec01107121aec1fd809f0d7a0e6c291862b0c6217742f185d7051a11cc14481530af6101c1fb801d0185037e60781a90d1a037a209c34122890fee34c8411007a1a3420982db01bd0c7604f8c55182a0b7c63740df802214641cb83910666077c1c483fb013e1af41cd86bb0c4a18ac31885dd0bc6175c737828d1bc615ec3cf801d01be1754290839707220ccc18e805f186d104604f8411183230b41708b9a85130a2452144119dba0b7c1718ba2880f027c2208c15168209e463443fd80ce08fc7c2429b813e30bc16e8bb8835306a42ba8bfc835310440d441e580aa45e20d4cbe90352303c0f2869d0d520c041fe8cb5008216b404f85230a32147c21d8c1f188217343e587c91d2a1e2c81a8b75107a27c414b8063080d079e04f8c1f04ea20fc65a41e597d206a42ba8c0f0b5a027c28c83910a3e1a7434886a90602137414d87cb0f923a543c58ed703ca31446178cc11f3a2dd47b190351f3e2e4c14b830f16c62f7479c8f8683cb147c28c84dd03ca147c28c84dd05361f2c3e48e951dae1e2c5b281e7188220f45e881a11b35079e04f84d30b6a28943f3804f06de30447fd90351679079604f824d162a134c51241a983ce1214607809f0d2206a42088b05164a07942c285ab07fa1a743548f2716462c543e587c90c82134c76b85b70f8a19bc336842b0792016c3049076882310fc60786910d52027c5f08c0b17f216143f78f5114b90ff621d865883531a4411d81a507fa022c0d48c0b17f22e644938bf087fb08ec0338fe68603027c2c2858118590a6e82085d10b5631420f3c1e717d109b665c830083cf15d4607851f07fa1044136804103ce3dbc852862108be0a6c11d8067034a02240d4869d09950a6e29185190a3e0a6c5aa8b4d08961a4a14dc39b07220ad404f847705363654611844b10310a6e5f28273053628fa23bc09f199a30ac6268585206a16bc7f4445f8aea0ff40f38f6f181e188422dc651180a2ff474f8b3483cf0ff4136804109ca116c3ee81e688b7010428c839122ee02120f3c45b0aea0ff4328841107360e4435c81e7052e0ad41598607018e117c13a8cc9189216143ec445f94aa41ec4dc41e78aea0ff4136865109ca116c020841108be079c23f84b488bf148c2038477088229446008bf508be2cd20f3c6b917122ddc5c6858504ea01840f38a55003e26e2272c45b0aea09b4328839b0a320e44033806500c6078c1598b6f096a03ac25844b5994630fc2c2877088b7303c2ba86a90f41101e28c839108b509b61fe84110aea303c04f807b080e09b46ca8c23160a113c4f68637049a11fc2728b7284db027c25a829913da09342ad87cb1d2a1dfc015826d162515b62d68fe0896b328c6648b1901e6162c21c882a880f01ec20886bd0b363dbc3028621080e15b465144078022101c04f86bb0d720a6442a8a5513da440412685a704423f8451c87cb0c1a3a5481a8b5c880f027c25a407b813e01ec7b78621080e12d66ca847d1855101e1398b55169a228c57c407b813e101c25980f300f6309c2f58cc880f7004425980f30882011c04f82751846113c2bf8bcf0b5a015c05587c90fa211f40148337096a11fc5cd807b16e6024c272824d1822210c45b8e3f1779139635e86b90b860abc30e44b3813e2c1413a8b1c880f101c6534441813e11042598c26888309d41398b588823027c1cd838905163dbc19c43fd8aea2ff42088c0f013e1af42208d95190e00e43108cab0b5220241fe886908b218142cc8caf09ca1bc2404c09f1b2a321c01c826b0efe3a543e58cb91f311bc63548c9e888310446078bf10c4230142208651813e2f82220c5a90882160c35e88691fc211643e587c91d2a203c13586050b32301c01c8e9503fa1eb420b81e50d72194457086090de11a4e35489f08cb31aa458a445b810a45dc78644118aea303c04f841108b61a742d2445b991e0ff40088c8f013e307464982750b16321c291847307360e2414686bd0d76294442a89ed08be18dc2bd869316923bac79e8c3b0ee22e021fec6a907f9104629184730aea303c04f86590b1220442d2880908b610446ca84070072441a208c45b013e11043848c2d082220663548c1e88b7027c1cd8389051a308c651827508b62142404c0110a4611cc04f839b07120a3435e86bb0b4e15ec4048c23194609d422d8858901307ac2d585af101230fc22d887090231a74607480988820ff434b8cb28e13162401c82751ff119666538cc908821a740088cc9013e1af435d85a519ae19642d385af0af607ac6244659813e309c01c84e50d5232f22bac6a7181d12ce13b8b38863b149418e8bd909662f5a292c9f513d20a6c25a45218a4a317225ac09f185609d466a44b3853609d44f240d781c6035a23aca2b13f2007c4d7441380ca0b160cd8084837b0d0c4044177893e1404263417580220f6412f82cd1cae3d7c0de83870cb2008c46b90fa82770e4c1c2830281af09cc16240219196230a003c0110a42001a00fc4a91c6e3afa00cc2c3198d004600c8bc70021006640e887f110d004623a8413002205d444340118032004400f8519010a04ec43c401f80422c0400c801f0a9214e406b8176804339640db88831022) (ReplayFast.packedGroup 6 0x101e2b88351059a15cc2b381e684fb2d6c13e43fb8cf62cda028c05108dd03a66e38d6501d234221cbc67b1d610e263738fd6867310e482b4011802238fa196c0111f890c9e0088fc283df00440f7431d802226b218ac0111df10c4e0088c2882cf00440b3415b8022056a185c01122c50c0e00891648603004485142fb8022305a162c0111d9d0ad60088e9a85430044733429b80223b7a14cc01110ad0a26008886a84db004442d423380222cea116c011163508960088b2a83fb004485841e7802230920d4c01117d5069e0088c1282df004460d414d802205ba061c011220101f60088ef280f700442bd40238022008a02fc53b0cf21b22024c0491fed016e079903080b316ac665401d807e2c3a000c001181e1a3c02c805f0352007402d80010b92027c1c48391072e0cc4125807b17ca0a640318f8506062e645f08bed0542302a03dc05b17ca303c0d4809f00b600742e4824b072e0e44198809f07360e245f68be918160c54314862f056a0a3429240598352007402d8001181e1a6c180868f17ca2fb45b78c0b0b5e01643e9807c80bf069c02dc01d0b9206a404f80c304a601ec02f8f230b86016c35c8a2b13f21834602405f803a17240d4809f0186094c02d807b0a320e4435c839700be01ac0f184748187016c03d801d0b92019c0a680c31e1e0c2a0a6c07b03cd030e22d8be880b7027c0d48001181e1a6c02d801d018605320f3c6bd0d721052061cc0f003a000434d83010d1e18a431780c30b9a1f2c74a809f17d22f847108c00829b10dc5fa407b80220004607869b003a1af435d814d03ce07f4775807b17d107f600e81fd062628a20fecc0f003a17240d483910712027c1cb80010d360c14347839b03fa1044260804b1d7a109485285670c6e39bc2368333038e462a0fec01d05f628120f3c14d0002303c34d80671fce0e2403380011f0a06a4208809f072e0c14607801d0b92147c26681e70c5e07f20f3c389013e0e6c291828d108a101c23c8a47148629142078bf080f7172404f839b07121884314828d0b4a0a6403d89ec829b004460781a9003a000410f86bb0d7a07ac110857b0d1e0534061839b07220ae40f3809f072e0e2434d830500b6004400e86bb0d7a07ac2bd85c90c6e166c0fec26d153d079e2e4809f04a61a6c18083891ef610441fb862f0b9a16945fb87cb00823a5478f840703f22f820a6c21d1fba303c3148bf508fe2dba061c5ab0b52336a02fcfd9066608b202dc05f17c1000600880c3029a079c14481eb003a17240d4809f0d7a1aec00085ad03fa089414d85c50af61edc2be84111e4e012c3e48ed71f3e2d0c2158bbd160a013c02d8233065a04040cd8b731d9e3a1a14dc0110a3e027c28c81fd03d61af435d86b909ba289456e86b30b3e3bac2bd8c2b04421d8a112c2890186000428f809f0a3207f40d4801d029a079c2e48389072e089433384dd153a34ec35942258512000404f81a9029a079c0f586bd07120e5c61785c50f6e0c1454f41fd813e134426984d5185e1a2c5de4001802206a400e8289029a079c0f5809f0d7a1aec1c485190d720e5c28f85850002167c262857b0606169c2e285d109ba1f2c74a829b140a2a8454e81fd044a00d4545866b17710a6e00881a90512079c35d86bd03d60534000859f0af6131428f85190b8a137406183fb0536320a000c011003a06a4144814d03d6172435e86bb0002166c3bc857a800306a400e85850512030c0f385c9058a31f466b85ad1e4e0b7c3e587c91d2a3b5c35981fd1f3e00045eb842b09a21a2a162c1a9003a161414480c3029a079c18e84110b5a3c9c02587c90fa23b5c19b8f9f17da0b7c3a58bdb164601b4162431d813e0e5c1c481a9060a00740f385c90d66199c18e833914850c7635c81e71542303c13a86e9152a0f0c6fa90ae818705340f3801d0352027c29185190a3e307c63c85851e4e1f2c74a8ecb175e131465f80c30f6a07e401889f11ede0c720a6c1e7003a06a40a68c8b013e307c2c286bb17a63c9c16d80c30f961eb474a8417101e12b43328599063b32f413a8c60829b079c00e81a9181e19445f8814d0b5a16141938f270fd62c2c3e587c917460cbc76b86f6829b053418e83270a32147c591868709ba2c941fdc4d315b50c767fe814d0b0a1aec2d68bd31e4e0b6c3e587c90f5a3b5c20b8f9f095a0fec5db86870cca166418e43fb97760cbe080819b007a178218ecbb317422ee42d5870883cf06a400e8289063a193c04f85810876307c06185ad1fd210dc2e4832f013e307c0fc81e718c10c763a8843b197e32d4008809f183e16140f586bd0d76167c262857b175e169c7f54289803a2e140d3c1a9013e00742e4824b1451037e19e909e818731e416f8cbe80bf2fb416f8c06803b2ff4607801d0d4a1aec60781a901861a6404f86bd07360e2428f828900be16542c984c7051a037c6308c6f063a2c2462c84af088e2a6a06fc09f034e037c1fd8c1f183a111c51440df81be28a21fdc3fb04ea32f46498cd7088e05321fdc9ed13ce0b7c64c8447197d069e04f8b0b160a12cc4398b2280bf1aec35e82890d1a030c04f839b07120e441cb8625034e07ac0f683310c561ba4146805f106e210202fc05f18a9069e00886bb0d7a069a144c0111cc6176206fcc7918e6111c58540c3813e0e241cb80c2803b)) (q (ReplayFast.packedGroup 6 0xedc26083f6812335042c285b900c21e6c684802b0fee1e2c3de87611aca0a5c04980d900d2362c45b809100f11fde2c28f5c8f3716147e486f38f16404c7ce8d648b1716e423f8d650b1637542c28bcf06561f248098d408b1711fc6b280630de6350401d90130e7e1e3c5098dbd1ede3f9c6ec82470b161dcc13a8db3006a07e46bc82df0f1b13146ee46f388fa376c37982731b7a3ef422c878d0e861f5c30f855d1bb11e3601884df8ee6187c6ec421b843635e42068ffd1bba1a7c6e8421b8b720184197874d0f36086c26f87e68adf15bc1238f371ba21d0627187f68adf362c6d9878d0e9a1eb43a0856e903b3b5c3f348199f3e362a3c8c18f031235e420b8d8a88cb177486b4095812a119422b4587836e14ec24f8f6d1751000e35880030d6d12de24d8f1a882310440ed44638846109423184b70a4d111e01684470f210036006800902f5100e20182410b0d204636a895a901f05f451a447b851e37e423d4809945a14cc4c047ff8c263aba3f7c6db0a1e3e3c1ad867b0c1e184c18986b086030d441804283813e0a0a0dec3a10379012604f8048875b0eb459847dd8dbe2e9a20cc037083115fe2bf8f748fb301547cb47d3867e41e22d4c5a91d151f1604f90248f6f027c5e547a1813e3fda0b2c35b02c915d61f0857488f3003423c42e386a22bf20d2c23b034907fe17181fe85370e3414d4597813e400a1fdc6dd07f500762cb801c8bfb17f464245f7878a17da3cfd0191cb50c461ba831083cf0f640f340bf994202fa180c3d906011c9e10b8726884334fc210477d87421df23bcc3a121f91dc62c9915a8ec70f3452f428986a20a2214fc3c5053d1d461e68e428e1300c482946fb8a1e222a37bc09f11811bc61b391728d3b0f1c7c4429b87360a6a14cc6db0531194624685cb89f6151a2e0d147198d073e0968c3c82fb14b42948981205628bc0be8651136623140e78a37079e170449a812d16be30f434e8a208b8319444d981cf0b9628da0e7c5c1146619444d988c502fa14a4517902b0a5a2604378893509e61bdc36f8491039d1bde49a89b314420f046738c571c72282c3c088628de30adc0968a21187a0f0434ec9f307463f422e0c5c114421a7451b86d187ae1b7c15d469d8a5a26042948a2f0b8228845af89350ca226cc2e5c8c502fa0f3c36890f08b8319444d988c502fa14b44c0852920560f043788a3721e2124488280cb0b8238e483e869d0f02266c1b9843d0b95170632889b31c4e38e43c088c502fa3cd41e0902b0a5a260429490f10922032c34e899b06e6015c21e85c08de319444d983c10a5228bc24f88c502fa14ec87884e92159194632888c48ddf3ce487146d189f628a2328c17d205614b44c08651146e1bbc3688a208ddf38a44f98e410af227f2368c651146e05f42948a2f205614b44c0869d07861b441fa8cc7074227cc6218a0a8da3194451b817d0a5228bc3c087890ff21dec37e86670922151c2748a2909f613c449a900b1465194636d86508d3b0b0416189fd13e61a4e12f8c708d1b0efc241875d0f4e0ddc62f46518a5a26040be80c51f52181c4fe8491019a120c3d387031faa28841df82c107ea150e1bb875c82fb150c0be8a208a87150c2a286d30a5228bc815852d13022d7c1d88935118a3f544d9868d14161bec6488c4313fa02744f982bf0ca11a3683f8a171d82051419f87390e56369c51441cf96be24d40e78fd51365073e1eb82bb1466051c3468a171d5e181c06584830ffe073a346c3d7057628cc1e38c4702821cec33386ff0d96181c065848282fb40ac296898102fa38a44f9417d8a8205f41f386d30a5228bc424852d13020e8c349869d0da20d9c3468a330642017c32d865f0c26183c03d46d187ce315c1b8469d8a8205f43698693142e0ef42a18529145e40ac29689810d3a24d41a08c5714161b4459788c48da30b2c1de87810f0638e43778b0313fa2bdc4d9469d8a1e04b461e89f30d26285c34e8a0b0d9334545ad840a8d3b0cf46d8468d9442285c1de8a0b0d1a0dc2349c67b1f1e0e2c430860713662dfc4fe468d86760d6c50b88c505960b0c156866d0f0626cc3778fa913f91a2e3768fd48d0f1bb489245eb8bd6445a337c031163e3b52336c3c11952311a174c33d05960ba232cc2c10ca33d0c06487328c5f1b6c464417182e23d32315c53521a9188629b90dc8bd71e0471c87f90bd5186e3738b328c131b9c35b4605857a0fba2f5c35d216643422f0c0a30381176636082a683ab183406781d48bab14d45a945d19326209a2d5c36f0b5516de36e8bc48b6b19ac2be424d810a0932225c147089505960b28f788b57178c89a45a78a76449a2ccc3c12301037615f80dc8afb0b2c8a6457b867a30ca2bac6170da108b615c822d056507b615c81ed0589004e00980090179074641181d08a4b102c74c8d148a430f041608eed1e85147e1ef8f408a3332742488fec89cb13c426ac4990a8d134e1609058896b14fc5a244b38cee186c7be445b87be116a257c6dd0a22433a23cc01b002a0c9a23bcbfb001a405223ac6d510c511ce29b86e507ae1b32237cbad0f01117e29d86c888b714e47a0801103bd112e1e08c5b03a10a1e7b08ebe85070a0c143839e854b1d6c15244419f0e0764756845501b102b613b80ac882f024c0218010882b0784208c381038d) (ReplayFast.packedGroup 6 0xbc2c0804b09823af481790a51b5211646cb8dd904ea0b7c0fc87431d2a1f5c3e591090be501366ce8005009a130481780538342365a026c02f0676172400284c50d6500be00284c51bba16046d9804d1b2e07a4817802f095a130412082351ba236a46848d9d08a241043e487cf0fa21e2c74183371f3a1f646b28d41082e1e443f184fe809b36cc00284c51bba1604025804d00b606846ce823b1b523424015805309823af485284591bb21dcc13a87431d2a1f5c3e585f30ac2173a029c04d047634240158da900b600146e880611b16014c0c4904f099e03fa030c1eb009604045b4819d00da0ca40bd80230a7a018425e84dc80c3012c75e8b0d1d85016e0268035047610fc684404d809a342421f8a28809b00140d2803583423672017c5a3062d00166d480051baa00bc6e8843b00c2134402d80351b2e168c0268d79205e028425684031b66064405584ff046e1ec440e8d9c805f00bc6b2805b006a365c02680051baa02b46bc406180b600d46cb804d005e35940028dd51af20184056cf471bba3e541208237202a36cc6ce8b871b1501860028dd51ba210ec2d6805b006a365c2d1804d03d200bc6b28d791812302c8178e99095a028426584031b6606440c58d8b015608dc6ce80610ff6376c056895f00c611040ae80da815b196c0d440ab9d4e084a050c0351b2e40bc25680051baa374421d802f1aca016c03185a3009a12ec6ee85810d6609047f782130112362c16d81810689016e684805b1b3a01540028dd51af200a421f80a11b8e03cc7e340a1800a37546bc8029006a365c4378dd9015603b4050405b800a37546bc8029006a365c02d8dd9015603cc0768dc70143410c6a0405b806a365c0178d65000a37546bc80a11bb63b8411a8db3031a188c6e3844f00b5028601a8d9708fa21bc6e34035805e35940028dd51af200d405080d91bb202b43e58e95206a1dfc6a0826b008e11c478540ad9a1202b46ea40d99a12375401a87731d2a1f2c056c43f0ad902866ea80a11d2a1f2c05640a1a06a1dfc3b98d4104d637642388f3c805f00bc6cb8d79006a02846ec87731d2a1f2c0028dd5015b16142d685cc814300bc6cb805d1b3a00146ea8d79006a02b414e8ddb0b860a5c2c2859b1ede3504071808f206a09cc337874708b20cdc2118009008208bc7448d0904a602841948d8a815b035c6a085ad0b0a3dbc6ec8fe90ee500be6bc85a3015a00bc6a0847f0fc2371a056c5a3009a302406c8d09015a08dc033810f172102b606c8d090b4600146ea8d9d1f3a1d34389847f1b8e0b1c74c87e11bb211646a080e3011e02b206cc00501b23752087c5c3009d03660738e99015611fc6ec846b1b8d00160028d6501b201cc6e340d9800a1eca04bc55f0aba1f5c3f240738c4e013e2408dda800b35e4002806900c601ac6c58d091b3a36a4014804f021e37447ac8ddd01b200a40878dd105c21e740398dc6800b35e460480051b2e1f146ce809700c2374481784bf1bba36a408d8245048634246d9802903ca0b840398dc703ae0ce2039c1e5204e3504076807303af1c2c3ba86a50692378208dc0051b2e013404b8dd11b5230243e28d9d00c24004135811b1bb6152c6e390271f2a35043af8d08823736a402686251aae1aac6f080891b66023468481e507da24aa04bcda9000a365c08d8d0918121f146ce8d79031e00a402a84e9021e1e6421e8d8b09a201e4382878b109e376c02a80790e0a1e2c7b1830f16ea0a5c7c381d903ae187c0268097048606d46cd40978f162dd414b90011d1a0ecc7b98f39012d046e02682451f2900166bc81a11b3a36a40028dc7204e350408d8dd103e2342411f80411f2907c6139803501da063c02b8be300e637743838e95171e1a846d9411b84e600d42d98d0901da015c0fd823d1b66079408d40059af206846ce8da9006a16540f88dd10b66342407981fb047a36cc0f282dd043212fc20f842508b2011c6a0827303ee1d0c3a38715066e001210ccd791a12377402b8be283f716cc68485bf04621a7c355830f1bba36cc0f2831a83e335e40d08d9d1b5207c4684823f1fcd07c6274806f01e611340c788bf112e08f40da4091812236ca0f2c193031a37443f48d78834301746d4418584ea376208ec6231b8d03fe6a08f6f1bb103663558db281231aac6e8405d8122068402e8d09005610e4219843d1b8e36f46e890270fd235046bc80ed0d5634246d9818d0c4e312c6ed405d834202442dc806101b236f401c842f1ba23cdc6d9805d0e9a3a543da869f1bb9017610c8b8b00ba0a5c6b28d8b00c63e9c80a40d9812216540d08041084a12b406c8dc7086a374480a8f371e8e1fa46c58db31bba35e401a80ff030a047206cc09100c203620d0c09100c20794684858b1b8e06846de80d9858e409c6ec8d4103f6036439f41a181220794684856f043636cc12381a1011507960f281f11b8d0796015809108fa03cc6ed81e50e0e3a5426f41f1805602440f8873f072b1dcc195c62d1bb107c603080d98f163d3c3138dda812301846ea858503e203646848709012103666ea81f10b72162c6e3832b01b107c66ea85b903e2085c21f8437086210ec6848dc71b7a374406c8041072a40d4031873f1aca1e2c5c540d99baa07c410b8d41012210fc218843b1a1236f46e8803b08da0e54009851d206e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a61118904834f1cb407e41a584be0e0c169828d1cc2011401141a1887e10cc707419d84022c5a0c9c5811c91064629c811d03bd063e3018e74831b02bc0e3418b8dbe21f2017c5110aa9003e007802e8313003c3f74187801e105a0c2c00f08b5060e007840682eb003c0ba416f801e0cb20b3c00f03dd056e0078314829b003c189411d801e059a08dc00f02b5044e007830a821f003c1814101801e0c0207fc00f05f503a600782c481cb003c14c40e3801e0a2206cc00f04d9030e0078232815b003c0fe40ab801e079a050c00f0351024600781a6811f003c0b74089801e053203dc00f018501e6007822480ef003c03d4023801e008a03ac2830421005e3068b7c801f21240f5800f002e07a42d585e3049901ce316828c80d33b0471d8e2480c30e84336405d871e146c36740578a6a141c30d40539c4a0514778405182a23542027c1471299013629c8049893620ca01cc49f0a02138201bc20517ed00d636a8906806718ec2f3863c80631b9c835402f81a603440118167167d00b62f1801184a200fc1254005802237540028dbd086200b468480051b7a00446ea8449000a36f40088eb31ba900b6017802d1b3a019c0188f851af236a40088dd5000a36f440987cb0f5a2db46ee86a30d3636cc8238de0806300b46ce82371b2e00446ea80051b7a00e42c188130f961eb4811402f802237542d6802d1b3a00146de8dd1005e08dc11d8d971b663ff44098d790f961f241978ed7103100be6e880111baa16b40028dbd0e82054c3f58d78805b00b46ec80111baa00146de85831b522de46ed811d002237542d780051b7a160c5e787c910ce1bcc6a0402d800a36f40088dd50b5e160c2e787cb0f5a00cc6a087c90de636a2015c1a308ed00460158011145100ae0178011805a3424008802b1b3900be0168d090062365c01f80051b7a10b46e386271f2a013a016c02d1b6600146de80111b3a00d401b8d79031e0154223802e806f00b46d980111b3a407c0294035812200b60088d9d00aa00146de802d0062365c01b80350e9a1d3c3d683370e9201e46e88181031a061c6bc8d8b02023a3c6ee858d088900de00284331b7900d60088d9d00aa00146de802d006a1e3c3cb8ed70e1e01e403b8181030e00dc6c587e709a2366a01bcd6501ce36a201ac0111b3a00d46ec861f1bb6213c6d44035800a36f401685892042145a018c035002300146de8011047e342421980371af200146de80110472365c2c8823f1a1200b411e8db31b5207ac02b87091a8200c43838e950ee601246ec8dc70c3e152a018c0051b7a00b40288853006101260028dbd002208e46cb8da9047e34240168394806f00146de8011047e342411e8db30472365c3218747066e10cc1134011806e365c02e8d09000a36f40088d790866015c386840d005e36ca01bc03700ba34246048da901da039c6a08d65008a01ac3d0403780c2017468480051b7a00446bc80371b5201246b2804d0f2e1c3c138404d809a0cac02e8d09002235e40028dbd0b123d246e8869f1bba10cc5b6404980c2017468480051b7a00446bc80370b7e3994187843300ae01d4383870b0f5a1dd45b68ddd00c2017468480491b661a641a38de0809b371c02e80691a1200140268dbc80d3371c68480f31b51018602e8d09002235e40c681831b663ad46c5405d802235e460485971b2e01746a080611aca01a46d48d651a82371c07280051b7a1174047859104e619ba034c62d1bb236a413c80051b7a118401b8793130610bc38b8dd10e8e1a7c0ff8ddc80c301746a080051b7a30242cb8d970b2200446bc8ee11b52376c23e8dc70c5a3764230882d1f1a10bc3ed8dd10f2a1a7c20c8ddc80bb00ec722404f809e3592008c0111a1200146de84331451004600883fd1ba2054c3f14049800a36f435586a11ba22dc46ee402f8d423772008c0051b7a0044684802f0092371c074804d888622fa024c02f00e63592017c0111a1200146de8c0900d63b840248da91bb6365c0178dc70c5a376421980570b622bec76c842a805f3b842a5401182a60ff46e880051b7a10bc2718a24800b001402580111a1200bc6ea804d1c8a3672026cda9000a00bc6ea87e91ba20044684804d02a61f8c2718d8b00ba365c80f87271b6501360178dd500223424015c24500a50046002802f1baa00ac6cb901f1b663024025804d1b161edc6ce81010fd237440c981e9181610f40308d6500d2105c0088d410132009c5d287990e0a13443c58f63061e05fc0ec8f21205d01860158d97005e37546048005009601346c587b71b3a1fa46e8843d203e36cc0c98da90f7a039c828874e809b00140178dd50fd237440158d97203e36cc0c9806f028606cc27187e30226367411c8930805700140178dd50fd2374421e8057005601346c5818900f21c1c3828e951dae3e7c2d88ddb09be36a2026c1a11b3a00140178dd50fd2374475a8db3009a1e3202dc04b1f7501362c7802b0e960b7c81d40319b16105c6b2402f800a13146ee8581005e00c4684804d1b2e00ac3da8e950f9610fc793404d800a1314017833b0b9240bc26086b280630134002804b00ce00c46cb85a3205e08dc1098131011100c602d8dd1005e00142628ddd0b02018400284c51bba0b7c3da81f9006235047b781851b51018674a87cb0f7d016e00284c51bba) (ReplayFast.packedGroup 6 0x126c0f541338dce017207ccaf3199e014e39d871d080a2b6a005c96900ba240c572805303de2b3c00582c307da0b041f48a63150a28cc3108af3082a277406591050e761ce437f876b2266181c360913f15820514192857d042e2ec4554400b92d2240c0f78acf15ca002c4ee83c10916032c4cd807115b5006e00d81cd0cce1cec71c884b0eb21e04303834a80370f041a08145039a1cec39c8e390eb21dac3c0823080172b94206800b07be017429c8969120607bc56780530da62b940c2855503d6147c0ef8a63026613a424280c70286029c55480f906861c6c3958da715b5002e572840d150a25a448180530da62b9402e800b15e62b6c066915d17fe1012005c5550a7206e435c83e31f9a3d6c0fd8cad1e7204cc005801b0132070c25c813e83df014c36982250119045e05280958916032c1c74069999e1cec37f915c80a725a402e8903012a2b3c08b89dd00a60b0c1608a63150a28cc3108af322820ce4560817907420fac0a286e715520d946c74053812a2b3c08b89dd078225a4481805d00a6188457980690b82298a034c96900d20cda029c9dd150a014c00f8af280a703240f783c100a5045e4818095159e2b9402e8117082b0b0c1608a63150a0614206411795ca045c206c533134907be1fd8ac0822f240c02e896915ca02545678117150a061428f8a630266031c0538aa909160d0c3804117822e0cbc57941178a6626941df8fcd1eb607ec53180a7198e452c3c3409595ca045c04a8af300ba240c20683d3053a269405281ee881b277400f8a84812b277402e8903012a2694206862100ba1b944ee896912062a1406482bf14c628cc1d7911d01b62b040bc9160881b10343108a84881b029482d80c9212a1c6208bc96900ba1a2c08b89a483df1bb40f780c11a85102e038848f01ed101e35d8ea8880b01c47354043876e010a201c3af2105045e29c86eb075a418409e8d7b022a045c552418f92fe0f4c1d7860304be063c8958ef70c790ff61ef81b90c060ecc12f8653200e334440a80b701423d7c0f6439586ba0e467f280f6871f1ccc1ae434da06e3af40e1416d876a010a02ec05d15e1056e14083b5059a0d44855816d08f2056c196c0e91f590b2605c900e80bb0174481831b05922b3c4b4832d15e60d341968af303ce2bdc54241e78582079c3038a7a869b14fc56789690da6031446490d90c0e19ec5428ac1077e0b0424880cd068207942a183ee86972014153432d868e2a14248832d14c61a4c1a4c52b15c90cb61e186d50586331c3c4877b065a151a1a3c6d506450d162f18ea685930b24578432fa2ba1e94254432d89f62b6a194d0e70b8a087434242c985920172191c49110350b261ea831b07623bfc519405d80ba2bc20e9cfcb10c503761a08cb080bb0374481832913ba2b3c19786b9078225a402e823d14c6097c5bd80c703a638e43c08863065a2aa41f983b306760d040ba8ac080bb185c1f086b907821b4c02e88610cce3e3c64e8ac10e7238e41a0814506161dac3c0832315522cbc1648e5314c50cbe4ee80dd12060ca45798acf0daa25a41978a63065a0ce6209833795824504519432f959e1b541e0896907460b0c2098cc715821e0471c87f906ba4344063860721d628ca194c329159d0cb61d283a1134a2aa4714832b98ae463a194c9dd12062a1418ac0c905823cfa06ecaf101ba15e418d40dd862a2eac06d83291476240c19580dd0a5a262a195c52d130d0ca62968970862b25a457989dd150a007c18d83b10da6023483f833b02f20c5218dc52d13490c5651989dd0762420c560814512062a14064836b01b6354a112c36b146502567dc8e79036e1ae429b840508e61b947c090cf012a0894865852683230f7c28f81df02aa03a2021c1c707ee010c0c84133876a071c7f181330322393c05f8fb483230f6c0c880931e81069605681a486270ec483943118cee212a0cec5e3033a1ad2187cebf019e1834842430b9e123b02181c50b0c350c063759092820f126c46c406d820e01b217dc3c3074612a415e8e2c85c31b8c7ea406d80da05ea16fc0a105710b7606780db1acd0b4e166834d1e650b1612f83d91cae17d46688815045602b214ec6ed108d0a6625280768513050c2d342838cc60d2a13cc14d0d5e17741bd807684eb143c1b3840b1a2a198c2d186b10d6e036429285e30c1e17f45ad42738cfa19cc03b427184ca0472136c3551e25090e1d2815103a107a61ea853d048629ba0d6d16d0162093408d81ac83c70d0c2cc41dd826a07740c381e8811314f404481e2849b02c405a8022848f07141c090f483bb14f424f81b703ba078420a808907223e6a122c3cf21e1090e0c381de848319e43174125894e05a40928fb6847f184c02f423b825a07148b6823a847b0b0c1e08fcb198d08ee87183830162048c08d80230702143c0d6c1ad03b508e61ef80e903b508d6161806084670ec4841423186220c8a117c6d507e5089e24d8f04844b15247dc8e79036e1ae42028095097100be373802e84371ae42c390e2807314d401c421989ae2d1a108c42302ed06161db83f9015e0fdc0598184840b3d6c3cf8ca108ad07fe37381ea83fb05243be41fb876e0fe40c383f683ef17bc31941f1859a2c9a0f7c6ed224507ae29c855683d314f484841e7819a124434641e5a1421e020ebc0e903c5)) (q (ReplayFast.packedGroup 6 0x2e436980350a7643645e2867903ba237423888b288ff177c8aa447d875226620f2c1e508b638a40f289b488f70b2c08a915888ef178c1b7915483cb02e436a81e508ae38a40f280b90daa0e3a235c3c108e906761b2819c83cb02e436981e51c52111c4d141e580be183c30382bb077619e45e2823f0d0614ec86c81e51d9a01dc05685dd115e111c20f41e588d6079424b80cb10bd11d6160904c83cb125c4e389cf13820e8419e80cd058207941f7446b95762a044ec8aa31f820b042354471819e217a235c3a11951118624f85031fa5113606580cd1379108633085dd0d6d0d161b28344883f107c2cf8420845f127c26e40b9889a08bc33180b90c0621940be40b98172268222ec2c1105d113e24f850321fd102624688f887d31234470422f81724014248844d0a06150405c83e904d6111c22d845708120f0c24e84590c06113c2968e3312e6264427d91050742244c71c8781045e0cf487c899488b714b44cc4409888e115c1e189a10a5a25cc40d80cb131a41dc303840888af14b44d444478a06127c29d90ac8813180c223825f1fbe178c2048e8d10720a3a124c50304923d321f4c44d093e140c29e81b9017213744d083e90493140c33e824888a340bc147444f9ba6373431886291b96373c2bf87d50f9616a2226c0b913451026301838d0702178c2ee8447081111262b985670cfa19943564447816e44c423d4445876e008c059917c83bb122447f40b98172077429d86790db615d45e28e2901b6359c2a0849d096212346e44443876e0fda05cc1dd0a820fe405c8491093a1b6c6e44441840238ba218c2c113f907760ee8e29107510ae059829083e30d440f84419876e06dc1cf8fa504be1872149cba9213a0c82106c20d1db60a4a20bc5291201105634980da881b187431a43ff878611d2177c09f05dd0fae876843109b1075e1ef81d68343068441843e98bd217f2124c49f029a09cc20d84c682c7097c0b1420386b209220b1c3b70405037e1d080de82b3058c0ac40b3815e02ca0eece2903ba0e3e2958ae883bb0fa40ee8e29071e0ce462b83cf0a56258c551914710c50fa671483b7038a463a1c7ce2913690d7619e83a10a9907760ee8e2911710d5e2948aa6869738945494349871a406403e41698a7a0f7c0f081df02d203a20eec1dd067338a48c74337893e1bea194c6171d7105660ac8022864b056408f81ae863701f41cf41dd876e140c1fc81dd07ed0a9e05783f884bb0cbc4ac4035806a23ca0c5c0d90c26062a118cf43019229320fac21d06ae450a036c06d056507ce06c8f7c816702cc011413383e607d4099411d9f5a0472014c3512011002e005908f0052002c4818acf05860b045318a851466097c118862115e60f0c12e908107b244fc1ab88d5043a277430380c70bea0d74369873d100214442f18dfa84bb188428886e70bc60dbc0918f710d6a01e445889a50712126c2998ae484632bc4567802912060b0c1188a6283f72d4430b83e10bc61b6c63186cb0ce202b20fbc3d9218107be2f1836f1ee21adc19486b482df171434241078936041a091c21f00fe454a088c5e306de44da07ac3df04be0edc0d68055047203a408d904903c1015608f83f68053002c02a908d00aa00a4531800b12062b3c08889dd01ea2bcc09189a50146032c1c7848f15b5048e1e08a631ca22aa400b8a85220a38e43c08cc7165e1b4c19d833d0a222b0451985e3043a045e87386b682230154017800a81eb002c25780558016423c578802914c6002c4818acf00aa2bcc36a83c3198e1e0471c80f5022232744ee41118a562b9429689a507be14a40918aea81eb2b3c57986d51c822a1202ac9030052298c0058055063603d44ee83c1047a1b4c430867b0cee19c45608c9d0a3238e4053878115ca2cbc03d833d0c322aa451980d9025617c207ac16f22da0d2202ac31b0052298c5428257077e240c005832513ba08f40648f430da61cdc39d8e390eaa1d643c082a7165e181c7c78ac1067a2aa4519812b076a178c0e4809d0cb2438424281f68053002c84783370016240c56781fb15e600a45428055134a00bc4ee811715ca126c30181ef0da618f42f18a3280ab1a4c0c283f915ca277404e809480532bcc1e18881030200bc4ee80c9199e1cdc39d8e390e3e1c743ac8781067226941d2853307de2b9424d86030a22186c853809d0d12134c84c876301ea0704247825d00aa1fd408880290de90ce61fc8e29013a416c57241fb83f60cda118c23106910cde578831b15e214ac7148ae4864b002c1f1853f1e223d6c36d838b0d9a2aa40a18ac10cce1df2118ce29063508960098ef483f712bc00541ad876e45fa091c50f038a04b48718383024606b20e6c36d07fd063e1b68eee82671be42b240f98c2e0f8412f8839200d014e2ee86348017240c02e800b00a6126c07c8acf0586298c51981078c061b9c84440f992d203e4542862115e6126c14e86ed020e26944ee91050e6e1c7c4bf818f1552298c08a83a90bc103e624d82c1057e2b3c5318a330dda180c8444053920601744b480f9039a2b3c3108af3078604cc4ee80cb00a632720f7c62115e60f0c7e583f5198e0e94531869313490736481805d12d203e40058621020e2bcc4ee80cb00a6441207cca8512d2240c09989dd019203e402e8f83001504ce005805d0266) (ReplayFast.packedGroup 6 0x227415e825720ce25b21c5c38b12c5110e23884290cf2002a1c5c95b129214741c543f3819a3eba1c5c93f077e0af444e891f12be029c064849510150c46370861306210d86335857a865731d48574243867a090a0ddc1bb03d9081604e80a507f2244a062c6dd018a16dc102420f92d225b478389568233046410780b70da611240628029040b14fc1f186b90409083e29589a1041e0cac551420f8a5602dc1f989d902322aec0148ae506c238e43c087390ed613cc4d086d308921a742f2833f0cce0434430844315962a041718a5a823300a429580b707e62b9436984490a820e2c26c8eaf0cf6276455186170c26183c2b987390e5615bc107811915c61b4c13c8359145915be1a18aca87e711245d589a086c3339c1b040b78ade0fcc224852b0052150402e84f30ae22aec2bc88ff159612442a387c10e06388c51680b715ee1fcc5d845798a8200a402e852b07e615c455d814909e605e44da8d8d1b060d043548d808ae315bc5cb84488adf00a41f984490a5615c42b78aa3001613cc55d81491596037c3c087a909b6199c317457193421124170856f87e600a40bc84490a562b9455185750ade15c44da45758292051c4e54571837a22e22b7c6df1b190fce2b8856f07e515ce6738a7513090fce295802907e62b9445c89b5037a2a8a1f9c3f3089115c688784488adf1124014854109b31b6c26c44cf89e60c12224c52b15d200a42958ae509e6463c4d084cf15961b542248aa307322aec182cb8302920c12224c6d5005214ac57284f307fe1e243bd84490a8d133e4d0918f18ae1ba47ea852b154600a457283b113b225dc39c876b091e133a2b6c34307420fba2b4c34105c5159671d82e387460efc302420b9d5e2c8410582e28ac30ebc78c455f8a5a25ba2aec149028e272226cc2cd07ba19ec7c7835110c2183c30984d88aaf1cf440090c28aab0c5c5254549877e218a0fdc6db0c2e07ec7c78faa8a3b1b6c57b8ca48a33113406d8f9089b309e428980b887e71b8c82e439d8db609ea1c3c393070a0c1a138ca21005b0d6410e802d001e23541389112860b19ac3d5420f89e644820b5c5131ba502e635a83330662178c2eb8f22805314ac01489628167038c1ce84d8805314ac05c854901720ca48c7816b0a56146401480b307860ef455e40b38a5600a457485190a56268453880b3004202dc1f987810ff21bf4333838682d714ac0108519016e1554014d18f0a56146401080b9134200a424f850321fe22e441d8a5b03c62a8a059c3430a3900a634083d9036e0ed41a88183059a3b3401480b30fda01dc0b58101147a083c011830504ca0bba2aacabb13b2104c574454d878203721c3c53d070d152e3c08e391f81152636990e50a32150e36a8ae88a3b0d0454645198a561464565451b87820e8c06e451981720f4c3748e7f134113de27b8a668a2f422451445018a66244a27fc541098513de36a8a4e89c7185486444e187623bfc4624007813e001a26fc9d30daa278a26cc35102e9135e27d899c899f41fc55d44c789ee2ed2262c30f122d13062968972817302e429586e91e0628b225fc0cd21dd12f657084fb12d912ee254890688f7103c6dc420b8b863c8a05bc3a314b5026e05b820a80fb01f404d4243878e090a03ac59d00e90bf61d4847a85df0bf4177418b8ae2062a0fac3d903e909d636d8274891f0f24247447d874211f225cc021001508fe36d823e8963097c46a418387b2060a249c3e30bed07461e081d0891f05242da41ed87be07b20bac3b302e911262468ad685ab0d0416a40b9817226d436a8449071d02e62408449017214ac45c801f15d1112629d8679231e0e1e24f850309b90d864ac8ec1155d098e36d8682817326d405c86d5071e098c05cc9b50a56090454080b914b60bec574431b947e29cc1d18e22862f0efc15e8cc685ab0e9484f4291a2be293a131c6d3178908a6766866100ed001e12f800682e700940b983868417237c06788b4804302e42478021007f3c0c462403d807e00f209dc2d500ed00f601e813b0415084e16c831a83cb053435941dd8cfa171a0d2ce99169e0a3209ec41b0991001e114813d000e0e7a0b9c5ef109904f616a822b034903567ee8250811b127c020808d01090106020803d09910236032909080e70c8c4f140218172123c8498073091e02e441a80730a12140c2478173017202341b0836b0d461a5c045826b0a8224d406a849d08b2180c09e8a29004201c46748cef19da33ac2de805881ab022c31e86031a7e124c1f58a2880e702e42478073011902de06580cd138501ce05c836d06d60d8424783af20fe150404580b70bba175c34a80d50802077406d838d1d1a01cc32a40d5875e06e429e83d503ca137205bc36d06d6022c1b083af20fe1b4405b867d08921ab424f80d5093a180c7808be681ab19f466284e30a7a035432a40b7862e127430186350c3a15a41318291051a02dc10944a584e60534358448f8dd202e2244c25f2096021c01f8dfc881b14ac4b143178c7600cc30e417381721ba404680b90dd2421c1b588210da2424c0b98603187a31c4164831704c6407c2b3840c82e7036c0458541093a1952059c22902e63de204dc0230166026a240c52b15010796252864b1f4a01da0eecf3b09c502e60f280b903ba00d42238e29120214c445341dd83ca))) (q (q (ReplayFast.packedGroup 6 0x108226dc4d908b5035606a863a89b329c425c85790daa1b4c238842180be181c5bf852914c10bee26c8421073e136c22384b905f5136e4d184d994e20fa41cf84d90a52007c57744d994e21b6c02f86070a520a1c2468ad8884315e422d43e980ba277402e83e914e213021f4c05d075508a676686db0cf208fc02f860f045201dc2ee86ac80e701cc45943ab8a52276a1cfc4db14d50d2629b8a78841b1b6c34184d8834f1134469405d841a01745b58a6a80bb083402e8a78820706e40d683b700aa391c72e834903920e7c0d3810280230944008901486bf092c00883aa841b01741068a9906be0dac505435f841a01747898a9880d701ac879425d89220fa2106c25d0ae6083412e857306be017412e857306ce039436d85dd0cc210847ad819f034617c418488ad16b6209450c4555857e095c2aa45738a3a097612e805d0a5a2dac728899884bb14b402e825d0da60eb402e83058a5a160c4cc425d96d60c14487895d112a097444a8e291c8224ea182cb6b0ae615fc182857994e23382182c0b7001613cc19180ff060a23941ed83510af1160e2948c57159915fe19188a0897f124425f457991ae43ca0f4cfb903d2071a2b9cb6b15a903f6038849901f915c62958aa28adf144c35b4109859e049c08484ca8a6f1b5454445278a5a244a25ac11912d912ae08c840c868f14b44c442fb8a5a262417d89a881333d6c0aa8fcd16ce14fc35c81b9047612d404c85270956069e2b580e480bb01740d38a6b0a5a39444c641a780ba0d1c0d3853711c50dee33a837a8a6f14dc072910f0fe611dc50545378a6e159636a8aac834f069c02e8e51200912ee1b3850f0cc61bc481486b10d6e0b447f9420d8a7e0d9c07286611cba08321a3c34711c60d1c02e83e7097600d42abc275082d12ee02e8e5100ba12ec13a89a2897712ec15e88d089770efc8c483f50f021fe425d4347834e0b041df83470daa2924556825714f6181c2aac491019a1d721a3c3e71e560b041df805d08ba1e043ab82d50a6e0f8c29f8a7b1f9a3ce430380c721c614a47928a4685ab14b44c841a780ba069c0f8c27503cf39444d141a780ba0d1c728845680bb01740d386d50a3a25b20d3c89d1292079c191896c80bb069c02e88e3200a0e6420b405d834e443c02e86d5155a1b54887852d0a5226a41cc8aee80bb443c02e853714d5017608c854103e2017416a84db89b615162948a8289b7315c18dc52d13190b5688785570f821c0c22e8317074a0c8c5338a37059226a20d3c1a707ce237447682d50a3a00d216ac2d50a3a241a16ac4cf09720bec46841a7834e0b5436a851d15110b560d38a6b023229cc1a587c10e060c6c16a898d13fa0b2610082c88697135453e41a7877e0b041a586d30daa069c2a08a93155a0904464805d0cce13cc26d41a78aaa14740d344db8682052426d87af0e061dbc47a41a789e61b541608ac50682052429685450a5226a45778ae1192201c46d3809d034d155636a800b048214b44d48a7108e314a4577434b8582046423885550f821c0c1a54555823211c42aa8557892225ea2aac00b048214de1918aac88e30b0429b84710f821c0c712845d062e285c1d28a4b04020b244ca447189e6135455a83411c4a0c140a487850e562b840cb80e508e205f229bc2c1001612e412085370f821c0c71285548a6f13541918ae08a03050c6d344d589f61352269ce3b19cd053636d867b1f1e1abc30786130299131636d86170c75055e0ab912882170e0c085443b9a4e10ec70942e99d821d9c1744443888601da249c75b1e49121e2b28ebe88e304342f841ab824206aa1f8c0cd019624621cac90902a224321c5c3f10f021d5c3b48492818b0fec06243018bba028204ac61710c219dc737406992d601a404a83010d0e1bb41c58947123a0e544b2840312a61a24333866b12c2141c23886b50bc624ba1cac38b08e215821c5c501090e1a1c06d8403075e1bb473c809d22463b8c835838d06d60e2c1ca8914890f28ec4b6439589164414065873b072a1bfc0d2915d1aba10cc4a2409580d202544b5447186d624ba14ec53920c9025604a829d0dda3c0c49785331215025604a893d128e131444c40958a021a2c04a848708e10e2e0bc80db0e463b446a84095812a0e2a262c2bf098a030415f84c51fb62442262c68b0626247400b896488e324e423884c4890f22748af8948812b072c2808e790626026c04e80951282252c44f848b07760afc40544718916223a1c5c68b062624821a9c3531dc502563768e7e80d325ac04a80690716256a221c3d9043a0d6404791428717258c1c5891f030a14021c5c6e7113a032c7e0873b0dfe44cc303895f0852002c29a850722d224d40eec5e31f6202b411081dc86233a4c49442c58aae311a102c3b3058901a6034896283ff1774300863c80d3256c4b58095126a25240348311113a247c0ff848522ba1e9c390820509a501a6188894900d22272188c38b0bc61b9c221894b112214dc188848b1f82032c42f873b0ce21bfc05691152265110e0e583150dce227c29b8897090e110a1c5c96d0a3a247a04ac96b0716258c4ad893f012a0b0c44e40bf8a0e19ac0054095926a227405386e708e2025448f853907be00b48358d3d017e077a238c62112d90e2e4b18949071611c449d895d22be2252238c38b127e) (ReplayFast.packedGroup 6 0x2ae13f836707be05540cf80e9070e02ac0f0409f801a03541b386610cba027c34f89a101220fc403d40d5801a1b244d1409f8cc619841ef81b90d320fc4129809f054102ae16f8515232500ae34c824b01420aaa006c00d011200ac16d8097229207ec036400d80560b6c04b80b3011200ac16d809703f600840064089823202ac2a0802b01120b6c04b825f03f6180c22084c281570224369802b05b6424c04b4089816e00ac16d809704be180c220817c805700ac255400d801a083c48f407581420b341a88183015601ec14d85ec805700ac105802b032d014e03a8acc805700ac36982db012e022462b805301aa1b5423840d585b6025c4bf858281130b6c04b897f00561b4c068805387c2185c4308ebb0cee01ec30c805303e500ae06a80d70a5a022416d80970a8203fc06e8c570a522bbc106802a81bb0f0461080dd132a42f44d440ff81ae035404482db012e03fc62b802b05a605f207fc52d1842104c4ca82d31301035e04485830112116a06ac00d01aa315c1d540d5801a1302015c52919c2298428d8abe802302dc014855505f5003616d8097002200344bf8af707fa00aa069cac90daa2b82006c011001a0b6c04b8af712fe14b462b80ba80570464036400d80221b4c16d809700560b6c04b800d01a603fc00880890a3a034629680bb93521b544cc408985b625fc04b402b875a00aa03ac6d515dd01b6408896c801b004436982db012e0f7c2a7800d005704644088af70969003600886d305b6025c1ef854f0a8200341b28af70985003600886d305b6025c1ef8541001a0ed4080812515ee00ac03685e30add01b618b857280571b4c2a785410cc2197405082b90536138c261400d80221b4c16d809707be153c2a08fcd03b6078401a853d001a00b4261400d801a328405d8ed319bd004616d8097045a004403a80290372038c1d9825f0cc60f7c01580d101a601b437b828b01122d2c0b340899df604e4006804703be1454266406d81a603440368b4b064d01b61d9825f1f42295c036402b8372038c015836505fd00ae01481b901c6198c015407585b6025c1fe801080db0ecc12f83df037200ac06880d301d20c74167809f191900ae12f83df03b611540368b9c8023087c0088351045a0b6c04b866307be06e4015807501d20b3c25181270212076426686a90d56000420d846308ce18f203ac41d027239f4266800d201900ae16d809707be076c16d8097045a198c008835106ca00ac044800b15ee0f7c83782651fde01d406a81371dd2379206ac0bb19be22ec46384cf111901d616d8097045a198c008835106ca00ac0448fef07be41bc1328af703720a5c35486ab00ea04dc6f28b5b02b501d605d8dab1ace375c03a8d4301ae3662015c41d027239f4157401185b6025c116866302fa0c3404485e3005a06e40d080d101a603a419382cf0946049c08481d90be2133401580110002118c1f8817b01a9068616d809707be076c16d8097045a198c0be830d0112178c01683df194201b477380bb03c214540d083450212132c5fd87c704a1068616d809707be08b4331802d00da078428a800b0bc62bdc0158c31040e337c15c8459014244f4685843f1bad056e0d0815a80eb0bac17c807504f9056e0ad8a248113198c1ef81b90a7a140c084800101d2022475043078d222e7a116c22d043f02dc2064207870a0e4c183844b04ca0e6c1ef8251040e087c8ba802287e308842ed825085ff097c22a42af87be00340ed422d85b6025c1ef817d0bc600044d18281045a426c042422d85020d941ef81b91862094c1288221043e08b4150c65d05fe0a82116c479065a0c9a0bdc3fd0d1e1a6c0bd80e9055e0b5c03d863682f70f7c0ed81e119420fc40bd80bb070a0b5c11690a688b3239c44b84cf11f5056e5078a2b099e24b2080c2cd07be06e41da815b0fda040222ac3df20de076a18bc3171d8a0e4c16888b10571112e1c98385110905be0b786b487e301b42bb830685430bc415042ab844201ec29b406d872601b2044c4550111081e06980d107be06e412982510556081c18e412587be049414080e91f5a022218bc56b0ace1a12182c3f10e450b8e248889c812f41b404b81970417315c29341978a52259a04bc22909a20e7c02e811908b20c5c36983050daa065c2568c570cc60b8c135860310ca112c0a3809702f2082c22b40979b12025c6c2444b832e0464331860310ca26ca171c05d073e08a418b8305032e315c36a82e308ae08a41cf83bf130a38e43c08541041a14b422542e38a82134426f820d02f2273c0a483411b020d944d941978daa13cc2688541032e051c1718513135214c45774513841a05e42898d82889726242b4899485c7065c36a84f31fc6043422583410a8214a4577820d157d065e08c84f30a82137c4ed820d139e05241a081970a6225ca0cbcfe31c5204344dd81970e5e0b8a2b9c5130d610c5e2798119060a0efc2bf89850a5a38e43c0831702fa15cc62b83470c061b5c04e88a7058212fa2b9c5730592268a2bfc3ab18ae13022bcc1790aba36322b9c3cb130a38e43c0852919c20c5c530455592a63c1c4b245378bda01da26dc187036508a6836822889b3178c35b44218c7218ec2eb807a879b0f341f4c60d0aa90bee05b89608453002c1f4839f05f6136426d86d50da6115c11484b90a06)) (q (ReplayFast.packedGroup 6 0x127404a409f82fa1b4c1b785e3026e02e488787f306de178c08b809f04a1045e072847f0bc60b6c08b41378cf241d205cc0b9001605f435f81370bc6057c2878ce082bf002c479842901b611346b9855b0f9a201c36c40b9801605f42f1836f0da6057c0c48f8f07ba19ec05c86070d5e105c0d18217035610a453e41ab85820eac06482a51e85068e19a833103460bc4127415f801605f42f1836f0da6057c27484f10d6a199c0d58ab482bf002c0af850f082e151416083ab00c214a455f415f81b6002c36986b50cce06bc0d8815f08522ad20d8c8ed0af622ca0d7c9c10af629ca0afc33d019a35b209dc05f0c1e08fc29d85dd0532057a05ccf8f0c1e1ffc1ad867b07ba42f41cb80b90bba04ea0d5c57b13a906861d090cc833f12746d2419b94c2131c525418b95662b34263895a82eb05d42be40dd8da63c0c0be4095a17a131406e82670bc60252004cc6706be1dc410a80091d11060e2b28a9882ff0e147374175a1521db20b3c15521c505960448a9882bf19e428484dc82b70d3c0ba40b186c602c20a7c3c107dd052e1d881e88233060408c4069881a01a209ec567031504ce1cf8a6881130604044409785b6025a096c181089102de0c080b68257140c252411b91a2441453340f781ee352413b872481ef37a45188e028057423c015408189b606d2015c52b010200ac56540818a5602040158a5a81030204015815f01ee04b45d481c3008e0a4a080c8ff0a422a02040c52b00562b9404083c1020203dc1d1802b023604ac1fa87811c72311c0c48a6d0a4223a208dc081020203dc25686bf0056000c36d88610cce2a8c2bd81828103046c4ee811b020203dc28786db0102374a095c2c311990406080811b005608f445c4101801604ac0b340f7a31e00ae07b802b02be040410d8ce082030404015800b027a23ca080c0f70056046c3dc8e390266274c4798f430a76040453c413380161ee471c8133005603dc4798f43029642f453c414b988e2aca099c02b02b503de0158a4f023600ac00188f30266274c0a58ad509220f3c2a38a9915920e9c065910521f21cec39e8ab30e3a0b2c21e837f01ee09bc4cd414b801600ac08d88f3026604f62488547026f13c4564413391e61ee471c8ad5220a274a097c4991f16002a015c137025e00ac0018f2902fe14840998781025e00ac0018a49147e294c4f980df0932292c2a3821d09e2059400541339c7204bc015811b026504de097802b02361ee471c81339f8226ea097c8d1005700ac11e802b000604bc4718133001619e436d832908be23743038b7e82670e8c20b818901aa23b2097c02b02be000c097800b120e105c19090f90c9e0f041d1881711c623b406f82cb067a1e043c1877703a21b143fc876504b2096c0a5814f0c161bf41738669026504be015812b8006241c09582bd0812238c09788dd11f20d6c15484f1140d04ae1e08cc70f021e2471c87f90ef604dc039c4090a8d00ae0b384910006046c4e3802b00e6111c1d5407380160eac0c489d5139e13c41ae402b8006046c0af8167138e0b0c1d1812b001614241d589e300e604b424f90c717520f0c4e090f9027a196c5ab83f5139e1e0416587f90eee26cc37e825506de178c333802b0d6904ae16183a30236278c1e189d502560fd20c9c3830391060e5748ae303122aea0bfc11b137505ee194800a82cf046c459415f88b614b41a3815f047a229a0afc11b0981056e08d89d2826f08641bc40dd8c2e131436d80dd0b2607ca06ac33d01a9049e1ad918307b2055c011411b8236049c09b850f06da04e209bc11b07c614fc09381370dde046c00183b9026e049c0af914f02b618ba0afcfcd0235056e1f186b90372062450f8a7a8273039436d8464826f2bdc08dc1270236002c12389a1024e046c005813182be06e424f853d049217e422987f0823704c409b81390006049c5af8571025a143c08d89b5021214ac55d41558a1e04b479684c90cbe23da09cc38f026f049c11d81318a5a262484790050922401422b852d13320f0c00c87890ef6151c278899c825f23cc08488ec82571e242789184824f04c44d181270a523c740958a8314c20e9c170812e826314a40018aa6825f29845668abf067a0af436d838a82572bdc093409982160262093c471082e049c1918544824f268c085918e824b43dc87a83811c9d046e1ad916a821745b40858155065a046a085c3df0472077c08f80550a2a042a090caf700b904265c18e2b01bd03fe24888a680eb129c323400380060b6c03a805d0afd020627889d48007003472882db00ea0e7c0068367045214b44d181310cc6143c71980030102116c61085212009020636f8283024226a203ac00d01fe1b2468a82090a1e198c1b3813101020cdc09181af0a4a0424265817f094201d2090cf071329040636d90d881ff268c728800c8163288c09583b505020724058824d02b201fc0d840dd8c2e1b6c31c40d7858625d206ac15103a1027e0d18f5a8103003472883df001a0d9c04f80d701ba06bc0aa80d50102046c07482650be20acc16f82370cba0c2206ec121025e066c11c40d7801a02ae28789a2813f00341ef83670372035404f81b5036604bc08d826505de42ea04fc0d5001a0d9c04f827f01ae067c0558ddf1b6a342c6bd85e30326375a055c19f0be202aa06bc1ab0471) (ReplayFast.packedGroup 6 0x1ee03d851d00f6002401580e5221e2bdc3f9847700423ada03dc0210a4e1b6c004802b03f6036c6b3807b116603344e0407b80121b6c01581fb01b6359c028c0cb00f5008604d802080533a1401540218042014400480b1005600a44dd891f11660b0c1a183730f12111c4ea877b025d00a6004802b005224fc11e889c8163014471481fb117200241d0852b020100a61d08343037a0744144800a80430b6c00480b10a7619e4010802900561b6c15d838116c20fdc78b813f020a139a058c6db00120ce401580090a8213ac0b5409b81361472028c05104820104028809b0a7e23cc57b86db14f60e7446486070cce057a04dc3e30a7e0b6c35c8009005603d408140518082014404d86db217a218433380b080a301040048051005502c608c89d2813f036c6b381a7019e274a04dc04111e6002428c408d801238a40154029801200a4010802a80a7002429489db0a9a2afa028c9b519c2073c22d404f82a2255a020cbab009e010428e404f80821b4409e86e30012002c781808d009e036c0bc8d671b1a0c140a381490abd01060048a3b0055002606e80410012060c00680510a4a014a028c0dd001201040c1800d00a2137c02e810b01a1010602080510012271c02fc00d04ea0eaa028c05101ba017c29580fc80bf014402f800b01ba00240c18541001a142429680bb0162130a02fc4d101ba00240288183001a1b4c29680bb076a12ec0f3405180a207c4006405181360024369809f001612e4194805f073e181c0288a48813f00242148a9e8137026c2ab800c80a30afc028409b8012238a046cf03027a0f5c30b90bd02fe41a2020c0090da63ea402e4035849a071a004c009008200d402940418da63c0c020406d81960e447d94041806a1b4c8478eb707623f5483f8935145e26cc2638a16806b002406c8035013601b4069807109f6027c005849f0a06010429e808d1a05010603680d309f600d403884df0196340c6b080412329027e06c80090311026e06c809f0136044c1db8693227202bc0aa811b0946048c222411b8a8200242614113813e026c16d86d30236002c5d4832116ae167c32d80a10226178c1b782531f620b1c31d411b8012143c04d82db0da613440f781138012036427f40fd8a862b2a06cc09b0f86027e004809f07ce034204fc45b01361b4c04f800b01fa00a429689810a060dac2f180d881fb002c04d89a10da614141e9818f06da0e1487c80d90bba178c2eb812b0c2239ba06cc6b70d6a3dc432f81130121027e29684291339026e004809b0692027c004809b01b201b40968e290235036606c80fd05821b5404f80090a82046c7148ae9092e067a07ec09f013603f47428ce081fb026c22d409f8136002404f834881f70cf40d0409f8136002427b811b031605d41df80d9057e026c004806d068615b404f87870f0a137c38e872b00da034c24c807109f6369c07e80fb028602740638410831705d436a8009071e002404d811b0316137c11d80538a52014a0c5c1750daa03641d3809b001211ac19e8ac521f2002c0c4c42901a505d60ba83cd01b105d604d800915a9046e00480d101374464004809b025a1b4c84389348137036436981750762046c04d8189223a3f5484389c1129229f403884fb14e60cfc76081452035062608d809b13f9046e7148174813705d41d880d900121b4c0c4911d1faa421c04d893f14960cfc4dd811b14a6051439c84fb0e56369a04dc1750762062406c86d3223a3bfc1dd836b1faa0afc0c583e90012036c248809b1ad60cfc4e78ab700e22e520c5c1750da6421c7ea8009031625b20c4c1750da63f544f980d9057e062400b89b28317036415f8017123d06260048a3682eb1b4c7818eb6818717e4061903f04f10366004803501b20f54270900481b32374459800908120c3c48340ab893a18ea03dc0cf11b901560dc83b7203206b402a821280a33d0c06483cb09250026004807b211e147201fc28d051e1694130804708da02f2004c07b00121b4c01f400980f61b4c004910d001201ec09e86d3217a013e33d835507ae1f7483f8f231c69002603d813d07ae1b4c00486171efe0e147818e6e801301ec368800b02ea00240bc818901b602ac0278050815703246a881470a5a0e52004c07b027a05d416d86d306da15840c585e30012319c31a860f01561ad435b85a101b1062e0ba8eb6831305d4260405181b60c14028894282eb01ec1eb83b101733bfc0be409f874202e203dc09f0a3a01ea0afc00b14f2256c55980cd078a12440a48174822f0b040fe407b822e23cc08b809f0da6057c87288610c2e42f4259800b02f2199c338807b0233256c1858ab280f70b6c369891f139204642ae833f00f636047d8837082bf045c0af8f8f0c0e124453c828713a5057e06d8117089a027c4e9895b1566062c0a28d51088e05e208bc09f0da6045c44e88b30232057c46e90e510c242f400586670361057e1a1848711a238a4802411782be42f406d81171ab20fb41608d5b06b227f20afc09f0da6057c0fd90e510c2002c33381890af6255c0f18a4a8313247c4e789bb02920b0c3be415f813e036c08b815f0042111c6ac88ab230e0b0c0cd415f813e045c00581791aa220344a481471381045e06680cb138102e61a1846a813f1504369817d013e02561f088610c2e12cc7d8867100f6)))) (q (q (q (ReplayFast.packedGroup 6 0x341fe89a0801b14b4020800f12e6002400c80030022003407c800f1e0e0084301881502b62652010c0090032003407c8f07000600440078173040a265200cc52d0032003c4c840198a5a008400c800f09ae244a010c52d003203e4278800f1339006629680410042013c00c800f0012244c4538995099e002c02e800f0a060cfc1e480090f721eec71c87f90e563b0436189730cce26742808f4c803314b400c805f001200ac1d7909700a5017e00c80f9001e00244cc81091329013e136804e80a7003c00488a7048a25ca027c52d009e0104007800900a6149c1ff87890ef6017607f854680a7003c4cc404f8a5a0044004802b0082003c4c09141005a25ca020c52d003100a630884428043003c4d1401980f6003e0208029011201cc02e802901120044010812d0d263ca4046805f0786014c0208009009e09742a387b90f821fe438186fd0032388c33389e7001e2902046c029008202241ab405d80a6208402e40538052022402089c7008200a4044805300e713ec54f405380be0f3c029804e80bf0104014808900422ab202ec04102ca00a2027c0290082022447140418082124403940418012010402f802907fe1e043fc90af0cce1e243bd804f00ba25ec2a3800b09d2027a039c0410052017c1ff87890ef6002420485cb11f1017e0108029025a00443498041068606040048a67120e0b0c0588372809f00a4020805f07fe1e243bd8009009e19444ea405f809e017a02ec0290012010405d83ff0f121dec20b84d50a522b62027c05d0052002402083a10686445c3c081bd0016013c2818b2c809f0024010802900820d0c1d091170f121dec0c0804f120d0176020800900520d0c1d091170f0238e47e0841680a70024878404180e601040108029025a06dc0048ce100022b2427d8053159e127c281848d0a8e1ee43dd8e390e5623cc88289d30a7a43fc7508ab308a60cfc280824880a700a45648011008200243e988f315661264029827113a5003e1ec821d001e447c05a81350325010604d8097004208cc56280411042278a020c029004200247608e390f7213545704029805200344a8802905c60024046804100ba00a44ab80df0f021fe48578667016e04243c4877b1c72002c2a3819709d2441448f809f8a7a08ba046c02912b601ce00883b107a602e202ec05d00e601041e18029016e002449f80190f021e2471c87f90ef642bc1718029016e010400486670a8e065c274808d001644140b8891e811b00a405b800909ca257a039c0290466256a02ec01100521a4c034400f86b2003c08e90de80830104014c029011a0044004802b01ea22e2014c08d01f2002429580d11e0e2aec0688011001200ac8a0817c800f097c1ec84070142097c1ec84071cda08ac00380ad0519004629680dd0022027c1ea802900e6017400483b10296002c06787d304663bfc4fa409f819e027c06980090052004402e83ff0f121dec039834a81f3002425c802a805300a429680dd80e6263204fc07314f100a6039809f0052252204fc09f00e600240158e2914fd033e03980ce81a701cc46e409f929201ce004809f0646401406980dd0022027c004814b120613cc25488010ef601ca06ec0d3013e004402e80090952200c38183ff11e5034e04f80090646034c80240d982ba174a069c09f00120c8c05bc83b011a227204fc021013e004404d80b708ae00840968009029638a473c800b013a13cc53382bf097d02de04d8021013e0604008805d00122b542a480b18f121dec027409f804225b4008805d0042002401584b9013e0e8404d845d0f121dec2728ae0813f002401580110042025c43b8a36812f008456a407b804226a2020c02112d9004600889c100120104191801100bf00844f14041802222ca014c00900510046008831b0012004400f802108ad004602f80110082237403d83cf001225244448a7c80f70044067404180821202008c009002212e401580b11e8638e43dc801f009f00840048491097a151a008c00900223d0c71c87b909ca007c0108ae08023004404d804f0812014a027c00900562272008c4d100be0084004809f16be100c374817900f614ac0648011082a3cc40278d5480f7027c201805f16be025c26888e300f630f4086889d11361794476407b801202dc03d8f071125027e02f8e2901a6027c03d40d3801202dc1db83cb2272027441d8f430a560324068873b1c7241f43ac87b909ca2b1c160852105e608c41bb83a10fea0a8a068c52b00422ba2067c021151102c604f809a80bf1514058805f0177008423840b18136237404fc009003d026e010890680f7002405b80210a56259202fc0090645014e0048734808300240e7802a8043008409080090082000c1d9805307c2185c07c825f0c0620e40b98e9d05de07244d0405380a6017c0204053801200841cf86db05b9010601081210042271c04f8041013605ec010800911c607ec1e08a4912a2134c00c404180420104004839f013e014c795807b08ba1e0471c8f43138d027e01080411531026e004802b00a7008416a802100a501ee01088e280a738a42b84035870600d2010c07b0302147404f8021008201ec23e852d01362694131844700a5027e36d800900f60604020809f06522bdc85e85790015027e36d800900f60604020851d013d026e00481bd12e5) (ReplayFast.packedGroup 6 0x3405d846b003203d2006d0e501ea0b0400640d383961b4c374812f01a203f4080804103a6034a097c6d3025b003c01580210742153206cc12f087204da027c12d0aea2ae2014c80f001e00d4057804100420d0c1ec821d06b23684161807b227e2c1c23f8028806b00d4027880e806b003c06c807d078201ec1618035101d0366016880e8153181c30b86c500fd025e369853d0056008410b83df012d029e1ef83b702c606ec05640979dca1de2022c09701b202a40224097814e028c04b404b842205dc0258e3c82770d041a180d2826704cc16080b4814b02940538988826f04d421b8d2a826b10d4097c43b087a384a094c129086e0faa096c575028a275a095ca1b06822842094c3eb085a10e4690412787860caa092c6631c79048e69f84508243126c31e411f8dda41a208ec66b0c1a1d441be87fc809f013c33a81f482370b2c08a82e4823316542cd863c822706040df8d76821711bc22e400380062782082c0031c95040e00189fa8203000c4e640ff800639ea07ec00311d503e600189be81eb000c54340ef80062b9a06ec003134d036600188fc81ab000c27e40d380062a42068c0031561033e0018ac2817b000c57640bb80062bc205cc003138902de001894e816b000c54b40b180062552057c00312d5027e0018a588137000c49940998006265a04bc003133d024e001898e808b000c452401b868205141e082c10192006a01bc3c1068205142098ec106ea0c7a003c007227e0f645838611088618048ab40078962024c02281b7076e025c01b8006808b12c410e8045050a080c049912c808b12c4049825f012e0a3402280bc812f17bc3008025000d0256728800880ef1aec35e8076811b1b4c08440898c0644c203fc00315e901860018ff080ab000c48280098012002c284862b00060074568402380120494005401d8012002c284862b00c21b6c004800b00c214ec5b3801d21ca09ec09d8023026e0cec1b7800d00a90186004800b0a1201fc87b90f5151e453c1c08089038e0934030917081130074004800b00fe2a3c03d800315ce2bd48af8a8680ff0074004800b0006277c00189e11e5201ec16190f900d6436a03ec00313bd01ee0018a6480df11b481b406d9a2237cc0778d468047008c001875280ab000c4d84023800623c446782bd11b5007684780158012002c284862b0012002c00a805501ea097c0d68e29076e0714284807b0022043c730828d013a02bc819801d093a0c1a00ec0030012002c0ac83250366008c24e871100de01fc7ca801d136228545138bc3086a01b202ac1ad076e1a040c68126802b0054017805500c30dbc40740558012002c03d8015021e43d41c690f7229e0edc284917108550056004800b0a1218ac004800b00f61a0433c83e5021e19f40d68e29076e142406d82a700c21a4434a801500aa0fda00ac3b7036e005416c8fa50c3a12743194061800600240058159064a06cc011807f1412018203dc009001606b415381592059018600889fb001e000c030407980062b7a035c003202d018600689de80bb000c53b89d10d122b4a02ac3b7036e04a408f80550a46084a02ac129023e01f2006c00315562b0c2a581a0801339440068511096e003400486e7217214540b38aa30a5e2a9a004c00d0012434c00684af0a2200bc37390b90ab2145424d8167069a0154035806100ba01ea039c36f0bc601448738f7102dd017602e807300f2276c1b08abe80f301e429789d880f313b41b0847b157501ce52989d5046a2ad2030c055001a1b9c85c85150a22156424d8167069a00240308a2f00e613b46dc840f145901ce2978ad680c30d6c10e85e321ce014202ac00d00d6002428886e7076e01e4091806107f2027485c85150ab2126c0b3834d090a00bc257805500e60d844d9407b885223e2039cabb0a5e2afa02ac9e300aa2b14483806f00d901ae2148ac880c30f641ad8161091206ca02ec90714ce0b0c02e405f8a72064202ecac500c2278a02ac5d115c1014e36d809480a30dbc26c404fa27e087423b80a0806b000c2f1910315be01bc7b3401980060e8485e8ac30af6035433386d310c10026728800914d600d48468035005e00647288009138e0c5454c40418006088a01ac009004200ae00181a88043000c5554009801200bc0018a87001200bc001801900120084160802b15ea01045328257009e03343a886670cd62b0c1ed815d06b60364199815700d600d2027c003003200ac57a804114ca457c5734041800638a47428ae70a5e2bb2015c0030032002401082c1077e0b6c35c80991e3a14fc1f18ae714f61b6c30386cd07e6015412b8a648043000c0e68ad080330024017801180062412004c0090022270437385112172156453e851501b6014424d81671ac213b4541401180062a1c004c00d003200243738511217215644ea851501b6033424d816713b200444ed400980120c5400cc00d11661b9c28890b90ab223e428a80db00a2126c0b388ff120200461a6840f09da35ba006c003063100268478009001a38a4007849b149e42dc3698a791c8223ca007c00315a1003600488f314f22b2c0068e8505210036565852f159900260018009001a0adc1138af4801300345af800915d214bc577400986260022006c00315a212bc56a400980060adc57a40038012004400780190006)) (q (ReplayFast.packedGroup 6 0xa4078405f93de00f61618a1a806f10a4000403381ee27aa014c0f301da352a013c0b1067a02da00fc0d90001006e0948000800f103c000c00100f2006c003899d053a023200dc01f153e00a400d8007133a0ea408a81c1004e294c05188f8804f09ac01384031569009e003899d0752006c0148115038214c44ea8079067e179418583c7028a3b0433381950e6e1ce423980270eca1dac57082fd0236123c2c78ed51d2e0352014d08f12bd007e83880788037006c03c83531451006e3988e3900f2423c55a895f00360a7476089d48037001c046899c8003000456440178dce126c874400780022b2441080790dda001c78189ae800f001c1d880790dda10041e88ab506262b8437681d50c1a0a1c85a800a800f01e41d8811f14f900060038a7d000201e47c1800100f212bc1fd8ab50dba031403488f900362752000c00115c1001e0008ae10c4201e2000c01f1c721e0400389d511f2000452982c307862cbc19d8029002e29f2014c01f0e7a200439d871d000e275451485e300f21b9c47c800114a60b0c1e180cb19122b5c24d8121071200cc2ff86070c2a028422186c71ee202fc55a401f800e275488288f8800f01e429c801f0052001c4ce402991f2000452983c3165e0b0c03c83e7012a257c2b6834100ea2a7a00fc07911f2000452982c30f021e1c3d1871d009a2b5c644915d018e147c53e400780f601e2000c079000e00043698a9f003e2754514820106ca178c5d8825300ce00f4042805f210214440ce401f80f200a400f899c805323e40148a7d199e1cec37f8007153e28a4164915d15ad00a60038001153e0f9c36988f901662ad401b899d002a1a4c4af8ad706823b04014873b0916032c00586ff09063b3430381dd145100de03c801f9452041c035400191f201fc4ea80011caa148453e899d000e2a7c03c80b3156a104c783895f0016144429a861b00d5000603f89d5000e2a7c00083e7036e00544af801f14fa395c55a8073006d007e03f801f13a901fe47c807900fe2b5c044899d030a0cbc53e408980d601fe0038a9f11f238a41fe8e55021629f2021c37119f900e63018120800f23e41f38079000e02544ce803913aa1b9c0214039807223e41f38007012a26741d0852114fa01fc55a9141145101fe03c824301be14c4005878115b214442ea404380f21434046403987ce1b4c47c8079000e025403f899c800f0e8447c83c3008627544af8343000e11d453e4007808602244ea895f0072267447c869315ae3f04065873b0dfe44cc3608a290616001c55a40898072267402183a111f20f0c04488630f0238e488289d4811323e4034891b0d2614844a24039808602241d0807913aa257c01c808d8a622b62044c0790da601fe044806a808701fc369895f0686010c4ce806b00f2022624d86030a2d010e47c8079030a010c8358a7d156a002c16080cd023901fe03c807f133a010c55a81090062002a03fc0790a7201ee299853115ae0c0c56c40398786218c3c087f9068606f45a3803903a101d60b68ab48073050c3338039001500a61e789851c721e045978a530e721dac54f8029156a334c039c217176228a2014c3cf130a38e43c08b2f14a61cec3ac8147036e038c1cc8a7d15b20b04064846b09de05041bb85d8801b0f9c0398029001901ce0e583e70082036c065807302663562039c3c100e6032c0e583e701b60d0c6ad810306b20072039cfcb0ad901ae2998ad6802b394400a406180c202d41d2809280c30e841d4809880a7032c06680f8803b004404480af101e0da403d804100420dbc067800f003a01ac1d080dd00a603d416080fb0f021fe43b485330a6203bc05e850f026204e405d906300fe19ac14f90c280a70104007801d01ba01ac067807b0042014c03f80610a6614c407780bd0a1e04c405d808d00e5018603f83df0bc60dbc067811104be2c1c03a86d3013a0a54287806080eb0e8409381090152199c05d807503d901ee02080210bc60dbc067807d1e2a003c00e806b0742037404b80f500a601fc6d08361058602ec03d8509013a1b4c29981270bd614c405480ef0cce088405e85fd03c9027628485e306de014435a8f71021e14c4048865f0179025e1608da0808b030469e80a5008a027a044c01901a6033c007807d002200ac01080a7017614f4120810107be31ac0078341005600841d083df01121b4c054809d00f6025c736409d802200ac01083a10da6388c3c3871d058603f2044c00f06820044044807b058603fc1564089901e022404e86070bc602aa04ec80f0a7a178c044849d013a07fc0198272811302240b4409d80f20f7c58385e3002203bc24e91330a6642240ff863b0f4e0374056807708321c840b1864505ae102c35680e903ae027480a80e08203003c008802b00420e840678341077a03d416080cd07de03fe3c3871d01fb101403c40a7814e01fc36d88c91f52199c08b80f4814f0b2c1a0866b0fa61ff40fe86d30c0e0b0416180f5101e01ec1ef8fb1160e097c07f80a701de14cc06e40198dd20062069c0d3001a0066781880e801b034c06783c7028a003c008802b025a0d0401083a1001a3b0471c8781165e053c03d82c1098603d42f1801901de14cc06e83b701fa04341fb40fd8616199c2f282e909d2459a00cc69301ba01e408a80710329003600780210742) (ReplayFast.packedGroup 5 0xbc283803300f200ec50d403380ce017c01d806f1d3234fc01940398026005c0348071145d009600f8013002e01a4033802f19f9006e24e8017803e00bc0098017013200ac0214017802e00bc01c88ad09361b9c0238049003e015c01786550d761b9c2f78025115a004c1b882d10cba01ac31d801b04d20ac421382ed180601b450e853112f101b6517853101ad01ae35586950aa21932024c02f09361954373863d009a19240248f55002e346201cc02f0936007c009803906e2015a01cc6e70071015e6d7808519f900e624d863f0c0e00e42dd802f0caa004c02b81ff001601ac033807500e62bfc036407380ae002c0498067005e126c32a801f00e601dc0a48a0c80ef33d43558cf680eb024c0338607003e00bc1608aff00da27d40a481990e5238e43fc8ce7218627fc07288a880db0ac403b406b92564634494862107fa24dc1628914803f004c036892b005e007c035801300ea141c005806700da012429c81790aba33ca023c4210602011a03ac06b096e007a035c01300d6007c19d802f00f601d4331807f1d320c2402d860880ff01a403381770016024c681407580f6004c0348067025601b4035833b005e23bc03a407b802601a4095806700da01ac00f833b005e142c4778a1d000f001c67f4075943a00ee038803a80e7015c0268f8680db004c035801f05860b041f6806d124a01a449189290c42015c1fe893700163c1c48a406d87da007c01780670dce342a035c07300ea01cc506833f1405011e00d863b02320282017c0130115007e05181048027011c00f8013005e397c72640478026007c4fb403b800e347a00fc0a3014a025424d88088027029404a802f00260894051849b014602742ac8013013a00ec0408013013a00ec353801e807700ec7ca40138146029404a809d008e00ec04384b70025011e03f80a3014a025404e802f00d603ac0738089162222f4589801f00f63474023806d0b2a108c234809b006d022624d80c1014e340c03d8cfe80ff027467280f301520234044807f1add02368138089011a35ca054c0891ae1029e12f846d034a004c1c08e76814b4234051d08f006b007400782c10069027e05081f6813b142401b402f805e423c04e82c1001d027607a83df21ea00de01b800a813714d4750409980ce026a03bc61100ed00d601a80f480031254000409389ea0002046c43f0001022621e8000810b10e4000407f8866000203dc42f000101e681b812280ab0f9c02a407780ee0ad203ac34306822802039c3111255009e09d802680e313e4000406d800213a481b804708da10942ca813480d7032c06689aa80cf01c4000402980da))) (q (q (ReplayFast.packedGroup 4 0x2314407801b00d22084000806719f5006e00d806502a63ffc0e1401b8a723ed40ef80630702020a00bc00d00f9004e02280108017009c068833f0169001606d80531ab1000651082c313e6203c0028001030a14c44c04001800228bc003c44f006d00162188a208003004c017801f002e01a40338cfd000e000400240078016005c003853112f90016009802f000a005c03480671a01001e0038a2e8017004c1b8800b005e001432a801700d2006c03389f71a023f8c2a98001030e013c679401b9dfa1aa40f5400b8026002a003c013000e002e012802b06e1001e0178013002e01a4033801f0086142c01780050caa004c00b806900ce007c33180070052346c7d0809314e2002a003c66305b6142c2568005002e26dc00385530015001e0028013002e01a4033802f01263494000803d000d00160178013002e01a4012801b000a0dc4510850b136e198c25682db00ce0b0c00380930016049424f8a7108c2012c02d82f720be00fc4f940079a5a34342c781f90e8a3a543ef87cb0cae158c32085cd1a5e1a546954005802600941b8801700d2019c0178a2f00660b0c2988005145a00ec20f89f2800b0b6c35586970d4600146838d050b0201643e58e9503f233e417a8e9905f2001c1fb897c806700dc00d8013145e00e400b806900ce) (ReplayFast.packedGroup 3 0x1ad432f86670cfe002414d809e8013036c029805d1ab6003400540078002140c01b4005803a000428780510cc6002400285e306de1ad42328035011e030c2fd8012800b0004287836f08ca000428785e306de3dc40488035000a0394003850f0bc60dbc7b886b5211218d424e81311161002e0c0800b0686001c05c4017803a001e003826d000300ac010800f003602bc05e801d00560d0c00080dd02260d6440740018686005c00e801100020d6404b802d01e9006e05e802b0022002400d40178056005c05e801b8a62037200bc00f0022002403e8011001a02ba00ac017015d0006407804d1042000400a80228003)) (q (ReplayFast.packedGroup 1 0x436d86d30006005401a83f50f0238e47e0807c800b003c0208055015e003400b807c8003005c002802b015e178c000801d06f60d640a680070d6e) (ReplayFast.packedGroup 0 0x370062004400c880f002e003c020800500c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26713 : (runProg 6 (evenMask 217) (s26713,get4 s26713 0) p26713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h35 h39 h46 h62 h72 h80 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s26713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,(R Z5340 u20 20),Z920,Z920⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6332 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u120 Z2773 120),(R Z7651 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z181,(R (R Z4685 u62 62) u126 126),Z181,Z181⟩,⟨Z1121,(R (R Z5557 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u39 (R u35 Z1996 35) 39),Z6524,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4887 u62 62) u72 72) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5972 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2269,(R (R Z6785 u16 16) u80 80),Z2269,Z2269⟩,Z3337⟩,⟨⟨Z565,(R (R (R Z5086 u20 20) u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1484 93),Z6132,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R (R Z5371 u20 20) u62 62) u126 126),Z969,Z969⟩,⟨(R Z1760 u100 100),Z6378,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 Z2868 120),Z7847,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z256,(R Z4757 u72 72),Z256,Z256⟩,⟨Z1167,(R Z5616 u100 100),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z6606,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z488,Z4936,Z488,Z488⟩,⟨Z1382,Z6016,Z1382,Z1382⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3399⟩,⟨⟨Z599,(R (R Z5163 u62 62) u126 126),Z599,Z599⟩,⟨(R u29 Z1501 29),(R Z6188 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2557 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4270 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,Z5431,Z1029,Z1029⟩,⟨Z1830,Z6424,Z1830,Z1830⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z297 u72 72),(R (R Z4790 u20 20) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1209,(R (R Z5696 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2177,Z6648,Z2177,Z2177⟩,Z3216⟩,⟨⟨Z511,Z4965,Z511,Z511⟩,⟨Z1419,(R Z6056 u88 88),Z1419,Z1419⟩,⟨Z2435,(R (R Z6944 u16 16) u80 80),Z2435,Z2435⟩,Z3489⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5233 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),Z6244,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2612 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4384 u100 100),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u93 Z1076 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z6468 u88 88),Z1943,Z1943⟩,(R u124 Z2987 124)⟩,⟨⟨Z354,(R (R Z4828 u72 72) u100 100),Z354,Z354⟩,⟨Z1323,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1323,Z1323⟩,⟨Z2238,Z6720,Z2238,Z2238⟩,(R u120 Z3298 120)⟩,⟨⟨Z546,Z5023,Z546,Z546⟩,⟨(R u124 Z1452 124),Z6094,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2495 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3546⟩,⟨⟨(R Z774 u80 80),Z5306,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2669 124),(R (R Z7488 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3976 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z5347 u20 20),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6342 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u39 Z2801 39),Z7742,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4732 u62 62) u126 126),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1140,(R (R Z5586 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u39 Z2032 39),Z6542,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u65 Z447 65),Z4904,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R Z5984 u88 88),Z1357,Z1357⟩,⟨(R u124 Z2278 124),(R (R Z6791 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3353⟩,⟨⟨Z574,(R (R Z5100 u62 62) u126 126),Z574,Z574⟩,⟨(R u93 Z1488 93),Z6148,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2528 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4184 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),Z979,Z979⟩,⟨(R u39 (R u35 Z1770 35) 39),Z6386,(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,(R u120 Z2874 120)⟩,⟨⟨Z267,(R (R Z4768 u20 20) u72 72),Z267,Z267⟩,⟨Z1173,(R (R Z5641 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u109 Z2128 109),Z6614,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3097 124)⟩,⟨⟨Z496,(R Z4940 u20 20),Z496,Z496⟩,⟨Z1394,Z6032,Z1394,Z1394⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6862,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3432⟩,⟨⟨Z611,(R (R Z5192 u62 62) u126 126),Z611,Z611⟩,⟨(R u29 Z1506 29),Z6202,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2576 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4306 u20 20) u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),(R (R Z5441 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z6432,Z1834,Z1834⟩,(R u113 Z2934 113)⟩,⟨⟨Z308,(R Z4799 u72 72),Z308,Z308⟩,⟨Z1254,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1254,Z1254⟩,⟨(R Z2184 u110 110),Z6656,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3258⟩,⟨⟨Z522,(R (R Z4977 u62 62) u126 126),Z522,Z522⟩,⟨(R (R Z1439 u20 20) u60 60),Z6064,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2466,(R Z6975 u88 88),Z2466,Z2466⟩,Z3496⟩,⟨⟨(R Z722 u110 110),Z5247,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1566 29),Z6256,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2628,(R (R Z7467 u16 16) u80 80),Z2628,Z2628⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4492,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,Z5516,Z1091,Z1091⟩,⟨Z1957,(R Z6476 u88 88),Z1957,Z1957⟩,Z3012⟩,⟨⟨Z360,(R Z4840 u72 72),Z360,Z360⟩,⟨Z1330,(R (R Z5816 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z551,(R (R Z5045 u62 62) u126 126),Z551,Z551⟩,⟨Z1456,Z6106,Z1456,Z1456⟩,⟨(R u113 Z2507 113),Z7106,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5315 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1615,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1615,Z1615⟩,⟨(R u113 Z2719 113),Z7547,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4012 u72 72) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z5354 u20 20),Z932,Z932⟩,⟨(R Z1733 u33 33),Z6352,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u120 Z2817 120),Z7762,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z218 u13 13) u37 37),(R Z4737 u72 72),(R (R Z218 u13 13) u37 37),(R (R Z218 u13 13) u37 37)⟩,⟨(R Z1145 u88 88),Z5593,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2039 39),Z6550,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3085 124)⟩,⟨⟨Z465,Z4912,Z465,Z465⟩,⟨Z1362,Z5998,Z1362,Z1362⟩,⟨(R u124 Z2287 124),(R Z6818 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3366⟩,⟨⟨Z581,(R (R Z5125 u62 62) u126 126),Z581,Z581⟩,⟨(R u93 Z1492 93),Z6156,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2532 49),Z7376,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4208,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,(R Z5403 u20 20),Z986,Z986⟩,⟨(R u35 Z1821 35),Z6398,(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R u120 Z2883 120)⟩,⟨⟨Z282,(R (R Z4774 u72 72) u100 100),Z282,Z282⟩,⟨Z1194,Z5658,Z1194,Z1194⟩,⟨Z2151,Z6622,Z2151,Z2151⟩,(R u124 Z3101 124)⟩,⟨⟨Z501,(R Z4946 u20 20),Z501,Z501⟩,⟨Z1408,Z6040,Z1408,Z1408⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6868,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3451⟩,⟨⟨Z615,(R Z5203 u20 20),Z615,Z615⟩,⟨(R u93 Z1529 93),Z6210,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 (R u35 Z2587 35) 49),(R (R Z7437 u16 16) u80 80),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4318,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),(R Z5464 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,Z6444,Z1838,Z1838⟩,Z2956⟩,⟨⟨Z340,(R (R (R Z4811 u62 62) u72 72) u126 126),Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6666,Z2189,Z2189⟩,Z3263⟩,⟨⟨Z531,(R (R Z4989 u62 62) u126 126),Z531,Z531⟩,⟨(R u124 Z1443 124),Z6076,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2482 u110 110),(R (R Z7053 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3506⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5263,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z6268,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7472 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3799⟩⟩,⟨⟨⟨Z159,(R Z4554 u100 100),Z159,Z159⟩,⟨Z1106,Z5527,Z1106,Z1106⟩,⟨Z1969,Z6494,Z1969,Z1969⟩,(R u124 Z3026 124)⟩,⟨⟨Z369,(R Z4854 u72 72),Z369,Z369⟩,⟨Z1342,(R (R Z5855 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2247,Z6763,Z2247,Z2247⟩,Z3318⟩,⟨⟨Z557,Z5067,Z557,Z557⟩,⟨Z1460,Z6114,Z1460,Z1460⟩,⟨(R u113 Z2511 113),Z7145,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3581⟩,⟨⟨Z883,(R Z5321 u20 20),Z883,Z883⟩,⟨Z1628,(R (R Z6312 u16 16) u80 80),Z1628,Z1628⟩,⟨(R (R Z2756 u56 56) u62 62),Z7629,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u20 20),(R (R Z5363 u20 20) u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1737 u33 33),Z6360,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2828,Z7816,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z233 65),(R Z4742 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R (R Z5606 u62 62) u126 126),Z1154,Z1154⟩,⟨Z2048,Z6560,Z2048,Z2048⟩,(R u124 Z3089 124)⟩,⟨⟨Z475,Z4923,Z475,Z475⟩,⟨Z1374,Z6008,Z1374,Z1374⟩,⟨(R u109 Z2320 109),Z6831,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3392⟩,⟨⟨(R Z590 u16 16),(R (R Z5146 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4256 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z5421 u100 100),Z1019,Z1019⟩,⟨(R u35 Z1825 35),Z6410,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨Z293,(R (R Z4785 u20 20) u72 72),Z293,Z293⟩,⟨(R Z1198 u88 88),Z5674,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2166,Z6630,Z2166,Z2166⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z505,Z4952,Z505,Z505⟩,⟨Z1412,Z6048,Z1412,Z1412⟩,⟨(R u109 Z2412 109),Z6882,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5212 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u126 126),Z6228,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R (R Z7446 u16 16) u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4334,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),Z5476,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1924,(R Z6456 u88 88),Z1924,Z1924⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4820 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1304,Z1304⟩,⟨(R u35 Z2209 35),Z6692,(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R (R (R Z3286 u56 56) u60 60) u62 62)⟩,⟨⟨Z542,Z5003,Z542,Z542⟩,⟨(R u124 Z1448 124),Z6084,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3540⟩,⟨⟨Z768,(R (R Z5283 u62 62) u126 126),Z768,Z768⟩,⟨(R u93 Z1590 93),Z6280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2661 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3814⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4584 u62 62) u100 100) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,(R (R Z5540 u62 62) u126 126),Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z6508,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z4866 u62 62) u72 72) u100 100) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1347,Z5956,Z1347,Z1347⟩,⟨Z2257,(R (R Z6779 u16 16) u80 80),Z2257,Z2257⟩,Z3325⟩,⟨⟨Z561,(R Z5077 u20 20),Z561,Z561⟩,⟨(R u29 Z1473 29),(R Z6122 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2516 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩,⟨⟨(R Z905 u20 20),(R (R Z5330 u20 20) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1632 u16 16),(R (R Z6324 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u120 Z2763 120),(R Z7639 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,(R Z5341 u20 20),Z921,Z921⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6334 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u120 Z2776 120),(R Z7668 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4688 u62 62) u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1128,(R (R Z5570 u62 62) u126 126),Z1128,Z1128⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6528,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,Z3044⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5974,Z1354,Z1354⟩,⟨(R u124 Z2271 124),(R (R Z6786 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3339⟩,⟨⟨Z567,Z5089,Z567,Z567⟩,⟨(R u93 Z1485 93),Z6138,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R Z5373 u20 20) u100 100),Z970,Z970⟩,⟨(R Z1761 u100 100),Z6380,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u120 Z2869 120)⟩,⟨⟨Z261,(R (R Z4758 u72 72) u100 100),Z261,Z261⟩,⟨Z1169,(R (R Z5623 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u109 Z2116 109),Z6608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3094 124)⟩,⟨⟨Z489,(R Z4937 u20 20),Z489,Z489⟩,⟨Z1383,Z6020,Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6847,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩,⟨⟨Z600,(R (R Z5176 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1502 29),Z6192,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u20 20) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R Z5433 u100 100),Z1030,Z1030⟩,⟨Z1831,Z6426,Z1831,Z1831⟩,(R u113 Z2921 113)⟩,⟨⟨Z298,(R (R Z4793 u20 20) u72 72),Z298,Z298⟩,⟨Z1215,(R (R Z5700 u62 62) u126 126),Z1215,Z1215⟩,⟨Z2178,Z6650,Z2178,Z2178⟩,(R (R Z3234 u47 47) u61 61)⟩,⟨⟨Z512,Z4967,Z512,Z512⟩,⟨Z1425,Z6058,Z1425,Z1425⟩,⟨(R u46 Z2447 46),(R (R Z6945 u16 16) u80 80),(R u46 Z2447 46),(R u46 Z2447 46)⟩,Z3491⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5234,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1557 29),(R Z6246 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4386,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R Z6470 u88 88),Z1951,Z1951⟩,(R u124 Z2988 124)⟩,⟨⟨Z356,(R (R (R Z4836 u62 62) u72 72) u126 126),Z356,Z356⟩,⟨Z1327,(R (R Z5800 u62 62) u126 126),Z1327,Z1327⟩,⟨(R Z2239 u99 99),Z6730,(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u120 Z3299 120)⟩,⟨⟨Z547,(R (R Z5027 u62 62) u126 126),Z547,Z547⟩,⟨Z1453,Z6096,Z1453,Z1453⟩,⟨(R u49 Z2496 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3547⟩,⟨⟨Z776,(R (R Z5312 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1595 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z7501 u88 88),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3984 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R (R Z5350 u20 20) u62 62) u126 126),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6344 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u39 Z2804 39),Z7747,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4734 u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R Z1142 u88 88),(R Z5588 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2034 39),Z6544,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3081 124)⟩,⟨⟨Z455,(R Z4905 u20 20),Z455,Z455⟩,⟨Z1358,Z5988,Z1358,Z1358⟩,⟨(R u124 Z2280 124),(R (R Z6792 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3355⟩,⟨⟨Z575,Z5109,Z575,Z575⟩,⟨(R u93 Z1489 93),Z6150,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2529 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R (R Z5381 u20 20) u100 100),Z980,Z980⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6388,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u120 Z2877 120)⟩,⟨⟨Z268,(R Z4769 u72 72),Z268,Z268⟩,⟨Z1186,(R (R Z5645 u62 62) u126 126),Z1186,Z1186⟩,⟨Z2133,Z6616,Z2133,Z2133⟩,(R u124 Z3098 124)⟩,⟨⟨Z497,(R Z4941 u20 20),Z497,Z497⟩,⟨Z1395,Z6034,Z1395,Z1395⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6863,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3434⟩,⟨⟨(R Z612 u80 80),(R Z5194 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),Z6204,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2577 49),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4308 u20 20) u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),(R (R Z5452 u62 62) u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,Z6434,Z1835,Z1835⟩,(R u113 Z2939 113)⟩,⟨⟨(R u39 Z309 39),(R (R Z4803 u72 72) u100 100),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1255 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u110 110),Z6658,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3259⟩,⟨⟨Z524,Z4978,Z524,Z524⟩,⟨Z1440,Z6070,Z1440,Z1440⟩,⟨Z2467,Z6984,Z2467,Z2467⟩,Z3498⟩,⟨⟨Z724,Z5249,Z724,Z724⟩,⟨(R u29 Z1567 29),Z6262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7468 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4516 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5519 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1962,(R Z6478 u88 88),Z1962,Z1962⟩,Z3018⟩,⟨⟨Z363,(R Z4844 u72 72),Z363,Z363⟩,⟨Z1335,(R (R Z5841 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2243,Z6759,Z2243,Z2243⟩,(R u124 Z3309 124)⟩,⟨⟨Z554,(R (R Z5049 u62 62) u126 126),Z554,Z554⟩,⟨(R u124 Z1457 124),Z6108,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2508 113),(R Z7107 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5316 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1617,(R (R Z6306 u16 16) u80 80),Z1617,Z1617⟩,⟨(R u113 Z2720 113),Z7551,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z5357 u20 20),Z933,Z933⟩,⟨(R Z1734 u33 33),(R Z6354 u88 88),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u120 Z2818 120),Z7797,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4739 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R Z5596 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2041,Z6552,Z2041,Z2041⟩,(R u124 Z3086 124)⟩,⟨⟨Z466,(R (R Z4919 u62 62) u126 126),Z466,Z466⟩,⟨Z1368,Z6000,Z1368,Z1368⟩,⟨(R Z2290 u100 100),(R Z6819 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3373⟩,⟨⟨Z585,Z5132,Z585,Z585⟩,⟨(R u93 Z1493 93),Z6164,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2549 113),Z7394,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,(R (R (R Z5406 u20 20) u62 62) u126 126),Z988,Z988⟩,⟨(R u35 Z1822 35),(R Z6402 u88 88),(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u120 Z2887 120)⟩,⟨⟨Z290,(R (R (R Z4782 u62 62) u72 72) u126 126),Z290,Z290⟩,⟨(R Z1195 u88 88),(R (R Z5661 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u46 Z2153 46),Z6624,(R u46 Z2153 46),(R u46 Z2153 46)⟩,(R u124 Z3102 124)⟩,⟨⟨Z502,(R Z4947 u20 20),Z502,Z502⟩,⟨Z1409,(R (R Z6042 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6873,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3452⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5206 u20 20) u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z6216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4328,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z5471 u62 62) u100 100) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),Z6448,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z343,(R Z4815 u72 72),Z343,Z343⟩,⟨(R u93 Z1292 93),Z5746,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u35 Z2197 35),Z6674,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z3264⟩,⟨⟨Z536,Z4993,Z536,Z536⟩,⟨Z1444,Z6078,Z1444,Z1444⟩,⟨(R (R Z2483 u80 80) u110 110),Z7057,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3527⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5266 u62 62) u126 126),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z6270,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7473 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3800⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4556 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1107,(R (R Z5530 u62 62) u126 126),Z1107,Z1107⟩,⟨(R Z1971 u110 110),Z6496,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u124 Z3028 124)⟩,⟨⟨Z372,(R (R (R Z4857 u62 62) u72 72) u126 126),Z372,Z372⟩,⟨Z1343,(R (R Z5862 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2249,(R (R Z6764 u16 16) u80 80),Z2249,Z2249⟩,Z3319⟩,⟨⟨Z558,(R (R Z5071 u62 62) u126 126),Z558,Z558⟩,⟨(R u29 Z1468 29),Z6116,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2512 113),Z7152,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3582⟩,⟨⟨Z900,(R (R (R Z5325 u20 20) u62 62) u126 126),Z900,Z900⟩,⟨(R Z1629 u16 16),(R (R Z6318 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2757 u56 56),(R Z7635 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u20 20),(R Z5364 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1755,Z6362,Z1755,Z1755⟩,⟨Z2831,Z7826,Z2831,Z2831⟩⟩,⟨⟨Z244,(R Z4745 u72 72),Z244,Z244⟩,⟨Z1155,(R Z5610 u100 100),Z1155,Z1155⟩,⟨(R u120 Z2070 120),Z6564,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3090 124)⟩,⟨⟨Z478,(R Z4927 u100 100),Z478,Z478⟩,⟨Z1377,Z6010,Z1377,Z1377⟩,⟨(R u109 Z2321 109),Z6832,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3394⟩,⟨⟨Z593,(R Z5148 u100 100),Z593,Z593⟩,⟨(R u93 Z1497 93),Z6180,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4258 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5422,Z1023,Z1023⟩,⟨(R u35 Z1826 35),Z6412,(R u35 Z1826 35),(R u35 Z1826 35)⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R Z294 u72 72),(R (R Z4787 u20 20) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1199 u88 88),(R (R Z5678 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z6632,Z2170,Z2170⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z507,Z4955,Z507,Z507⟩,⟨Z1413,Z6050,Z1413,Z1413⟩,⟨(R u109 Z2420 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5220 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z6236 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2602 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4336,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u29 Z1051 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1936,(R Z6462 u88 88),Z1936,Z1936⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4821 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1307,Z1307⟩,⟨(R (R Z2212 u41 41) u47 47),Z6696,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z543,(R (R Z5010 u62 62) u126 126),Z543,Z543⟩,⟨(R u124 Z1449 124),Z6086,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2490 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3542⟩,⟨⟨(R Z771 u80 80),(R (R Z5296 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z6284,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u124 Z2663 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3816⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4616 u62 62) u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1116,(R Z5545 u100 100),Z1116,Z1116⟩,⟨(R Z1976 u110 110),Z6512,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z378 u16 16),(R (R Z4867 u72 72) u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1348,Z5960,Z1348,Z1348⟩,⟨Z2260,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2260,Z2260⟩,Z3328⟩,⟨⟨Z562,(R (R Z5078 u20 20) u100 100),Z562,Z562⟩,⟨(R u29 Z1474 29),(R Z6124 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2521 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3594⟩,⟨⟨(R Z906 u20 20),(R Z5335 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6326 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 Z2764 120),(R Z7640 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3888,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R (R Z5342 u20 20) u100 100),Z922,Z922⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6336 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2785 u126 126),(R Z7672 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4702 u62 62) u126 126),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1138,(R (R Z5575 u62 62) u126 126),Z1138,Z1138⟩,⟨Z2030,Z6538,Z2030,Z2030⟩,Z3051⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z5976,Z1355,Z1355⟩,⟨Z2272,(R (R Z6787 u16 16) u80 80),Z2272,Z2272⟩,Z3351⟩,⟨⟨Z568,Z5093,Z568,Z568⟩,⟨(R u93 Z1486 93),Z6144,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z4136,Z35,Z35⟩,⟨Z971,(R (R Z5376 u20 20) u100 100),Z971,Z971⟩,⟨(R Z1762 u100 100),Z6382,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u120 Z2871 120)⟩,⟨⟨Z262,(R Z4763 u72 72),Z262,Z262⟩,⟨Z1171,Z5632,Z1171,Z1171⟩,⟨(R u109 Z2121 109),Z6610,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3095 124)⟩,⟨⟨Z491,(R Z4938 u20 20),Z491,Z491⟩,⟨Z1384,Z6024,Z1384,Z1384⟩,⟨(R u109 Z2326 109),Z6856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3422⟩,⟨⟨Z605,(R (R Z5181 u62 62) u126 126),Z605,Z605⟩,⟨(R u29 Z1503 29),Z6194,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2574,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2574,Z2574⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4276 u20 20) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,Z5434,Z1031,Z1031⟩,⟨Z1832,Z6428,Z1832,Z1832⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z299 u72 72),(R (R (R (R Z4797 u20 20) u62 62) u72 72) u126 126),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5707 u62 62) u126 126),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2182,Z6652,Z2182,Z2182⟩,(R (R Z3235 u47 47) u61 61)⟩,⟨⟨Z518,(R Z4969 u100 100),Z518,Z518⟩,⟨(R (R Z1437 u20 20) u60 60),Z6060,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u46 Z2449 46),Z6952,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3493⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z5242,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1564 29),(R Z6248 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4388,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1954,(R Z6472 u88 88),Z1954,Z1954⟩,(R Z2997 u126 126)⟩,⟨⟨Z357,(R Z4838 u72 72),Z357,Z357⟩,⟨Z1328,(R (R Z5805 u62 62) u126 126),Z1328,Z1328⟩,⟨(R Z2240 u99 99),(R (R Z6733 u16 16) u80 80),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3300⟩,⟨⟨Z548,Z5028,Z548,Z548⟩,⟨(R u124 Z1454 124),Z6102,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R (R Z7080 u16 16) u80 80),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5313 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R (R Z6300 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u49 Z2682 49),(R Z7505 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3996 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R Z5352 u20 20),Z927,Z927⟩,⟨Z1712,(R (R Z6346 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u39 Z2807 39),Z7753,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4735 u20 20) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R Z1143 u88 88),Z5589,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2035 39),Z6546,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3083 124)⟩,⟨⟨Z459,Z4909,Z459,Z459⟩,⟨Z1359,Z5990,Z1359,Z1359⟩,⟨Z2281,Z6799,Z2281,Z2281⟩,Z3357⟩,⟨⟨Z579,(R (R Z5113 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1490 93),Z6152,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2530 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4196,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R (R (R Z5388 u20 20) u62 62) u126 126),Z983,Z983⟩,⟨(R u35 Z1819 35),Z6392,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u120 Z2878 120)⟩,⟨⟨Z270,(R Z4770 u72 72),Z270,Z270⟩,⟨Z1190,(R (R Z5652 u62 62) u126 126),Z1190,Z1190⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,(R u124 Z3099 124)⟩,⟨⟨Z498,(R (R Z4942 u20 20) u100 100),Z498,Z498⟩,⟨Z1406,Z6036,Z1406,Z1406⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6866,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3436⟩,⟨⟨(R Z613 u80 80),(R Z5197 u20 20),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z6206,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R (R Z7434 u16 16) u80 80),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),Z5459,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,Z6436,Z1836,Z1836⟩,Z2942⟩,⟨⟨(R u39 Z310 39),(R Z4804 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1281 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2187 u110 110),Z6660,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3260⟩,⟨⟨Z528,Z4980,Z528,Z528⟩,⟨Z1441,Z6072,Z1441,Z1441⟩,⟨Z2469,Z7017,Z2469,Z2469⟩,Z3500⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5253,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),Z6264,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7469 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4548 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,Z5523,Z1096,Z1096⟩,⟨Z1963,(R Z6480 u88 88),Z1963,Z1963⟩,(R Z3020 u60 60)⟩,⟨⟨Z365,(R (R (R Z4847 u62 62) u72 72) u126 126),Z365,Z365⟩,⟨Z1336,(R (R Z5845 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2244,Z6761,Z2244,Z2244⟩,(R u120 Z3310 120)⟩,⟨⟨Z555,(R (R Z5056 u62 62) u126 126),Z555,Z555⟩,⟨(R u124 Z1458 124),(R (R Z6110 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2509 113),Z7121,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5317 u20 20) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1624,(R (R Z6308 u16 16) u80 80),Z1624,Z1624⟩,⟨Z2731,Z7611,Z2731,Z2731⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R Z5358 u20 20),Z934,Z934⟩,⟨(R Z1735 u33 33),(R Z6356 u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u120 Z2820 120),Z7802,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4740 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R Z5598 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2043,Z6554,Z2043,Z2043⟩,(R u124 Z3087 124)⟩,⟨⟨Z471,(R Z4921 u20 20),Z471,Z471⟩,⟨Z1369,Z6004,Z1369,Z1369⟩,⟨(R u109 Z2318 109),(R Z6823 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3375⟩,⟨⟨(R Z586 u16 16),(R (R Z5136 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1494 93),Z6172,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4248 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1017,(R (R (R Z5410 u20 20) u62 62) u126 126),Z1017,Z1017⟩,⟨(R u35 Z1823 35),(R Z6404 u88 88),(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z291,(R Z4783 u72 72),Z291,Z291⟩,⟨(R Z1196 u88 88),(R (R (R Z5670 u62 62) u100 100) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6626,Z2156,Z2156⟩,(R u124 Z3103 124)⟩,⟨⟨Z503,(R (R (R Z4950 u20 20) u62 62) u126 126),Z503,Z503⟩,⟨Z1410,(R (R Z6044 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2409 109),Z6877,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨(R Z617 u80 80),Z5208,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),Z6220,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R (R Z7443 u16 16) u80 80),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4330 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R Z5472 u100 100),Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R Z6452 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R Z347 u72 72),(R (R Z4816 u72 72) u100 100),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u35 Z2198 35),Z6676,(R u35 Z2198 35),(R u35 Z2198 35)⟩,Z3274⟩,⟨⟨Z539,Z4997,Z539,Z539⟩,⟨(R u124 Z1446 124),Z6080,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7067,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3528⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R (R Z5275 u62 62) u100 100) u126 126),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1582 93),Z6272,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7477 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3811⟩⟩,⟨⟨⟨Z163,(R Z4564 u100 100),Z163,Z163⟩,⟨Z1108,Z5533,Z1108,Z1108⟩,⟨(R Z1972 u110 110),Z6502,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z374 u16 16),(R (R Z4859 u72 72) u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1344,(R (R Z5868 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2251,Z6768,Z2251,Z2251⟩,Z3320⟩,⟨⟨Z559,(R Z5073 u20 20),Z559,Z559⟩,⟨(R u29 Z1469 29),Z6118,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2513 113),Z7157,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3585⟩,⟨⟨Z901,(R Z5328 u20 20),Z901,Z901⟩,⟨(R Z1630 u16 16),(R (R Z6320 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7637 u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4076,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z5366 u20 20),Z967,Z967⟩,⟨Z1756,Z6364,Z1756,Z1756⟩,⟨(R Z2839 u103 103),Z7829,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z247,(R (R (R Z4749 u62 62) u72 72) u126 126),Z247,Z247⟩,⟨Z1158,(R Z5611 u100 100),Z1158,Z1158⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6602,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,(R u124 Z3091 124)⟩,⟨⟨Z483,Z4928,Z483,Z483⟩,⟨Z1380,Z6012,Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6840,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩,⟨⟨Z594,(R (R (R Z5155 u62 62) u100 100) u126 126),Z594,Z594⟩,⟨(R u93 Z1498 93),Z6182,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4262 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z5426,Z1024,Z1024⟩,⟨(R u35 Z1827 35),Z6418,(R u35 Z1827 35),(R u35 Z1827 35)⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R Z295 u72 72),(R (R Z4788 u20 20) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1203,Z5679,Z1203,Z1203⟩,⟨Z2171,Z6636,Z2171,Z2171⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z508,Z4957,Z508,Z508⟩,⟨Z1414,Z6052,Z1414,Z1414⟩,⟨(R u109 Z2421 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5224,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z6240,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4364 u62 62) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z5480,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1937,(R Z6464 u88 88),Z1937,Z1937⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z4824 u62 62) u72 72) u126 126),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1321,(R Z5778 u100 100),Z1321,Z1321⟩,⟨(R Z2236 u99 99),Z6704,(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u124 Z3296 124)⟩,⟨⟨Z544,Z5011,Z544,Z544⟩,⟨Z1450,Z6088,Z1450,Z1450⟩,⟨(R u49 Z2491 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3543⟩,⟨⟨(R Z772 u80 80),(R (R Z5301 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1592 93),Z6288,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7486 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3817⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4652,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1118,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1118,Z1118⟩,⟨(R u39 (R u35 Z1983 35) 39),Z6516,(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z379 u16 16),(R Z4871 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1350,Z5962,Z1350,Z1350⟩,⟨(R Z2263 u60 60),(R (R Z6782 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3333⟩,⟨⟨Z563,(R Z5079 u20 20),Z563,Z563⟩,⟨(R u29 Z1477 29),Z6128,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2522,Z7277,Z2522,Z2522⟩,Z3595⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5338 u20 20) u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z6328 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2770,(R Z7641 u88 88),Z2770,Z2770⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3889,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z923,(R Z5345 u20 20),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6340 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2787,Z7711,Z2787,Z2787⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4704 u62 62) u126 126),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1139,(R (R Z5579 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u39 Z2031 39),Z6540,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4903 u62 62) u72 72) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z5982 u88 88),Z1356,Z1356⟩,⟨(R u124 Z2274 124),(R (R Z6790 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3352⟩,⟨⟨Z573,Z5096,Z573,Z573⟩,⟨(R u93 Z1487 93),Z6146,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2527 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4152 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,(R (R Z5377 u20 20) u100 100),Z972,Z972⟩,⟨Z1763,Z6384,Z1763,Z1763⟩,(R u120 Z2872 120)⟩,⟨⟨Z263,(R (R (R Z4766 u62 62) u72 72) u126 126),Z263,Z263⟩,⟨Z1172,(R (R Z5636 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u109 Z2122 109),Z6612,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3096 124)⟩,⟨⟨Z495,(R Z4939 u20 20),Z495,Z495⟩,⟨Z1385,Z6030,Z1385,Z1385⟩,⟨(R (R u109 Z2328 109) u110 110),Z6857,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3430⟩,⟨⟨Z606,(R (R Z5185 u62 62) u126 126),Z606,Z606⟩,⟨(R u29 Z1505 29),Z6196,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2575,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2575,Z2575⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,Z5436,Z1035,Z1035⟩,⟨Z1833,Z6430,Z1833,Z1833⟩,(R u113 Z2933 113)⟩,⟨⟨Z300,(R (R Z4798 u20 20) u72 72),Z300,Z300⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5708 u100 100),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z2183 u110 110),Z6654,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z519,Z4970,Z519,Z519⟩,⟨(R (R Z1438 u20 20) u60 60),Z6062,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R Z2460 u16 16) u47 47),(R Z6971 u88 88),(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,Z3495⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R Z5245 u62 62) u126 126),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1565 29),Z6252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2626 u99 99),(R (R Z7466 u16 16) u80 80),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4416 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R Z6474 u88 88),Z1956,Z1956⟩,Z2999⟩,⟨⟨Z359,(R (R Z4839 u72 72) u100 100),Z359,Z359⟩,⟨Z1329,(R (R Z5809 u62 62) u126 126),Z1329,Z1329⟩,⟨(R Z2241 u99 99),Z6741,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z550,(R (R Z5040 u62 62) u126 126),Z550,Z550⟩,⟨(R u124 Z1455 124),Z6104,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2506 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5314 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2708 113),Z7530,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4010 u72 72) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R (R Z5353 u20 20) u100 100),Z929,Z929⟩,⟨Z1723,(R (R Z6348 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u120 Z2815 120),Z7758,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4736 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z5592,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2037 39),Z6548,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3084 124)⟩,⟨⟨Z460,Z4910,Z460,Z460⟩,⟨Z1360,Z5992,Z1360,Z1360⟩,⟨(R u124 Z2284 124),Z6805,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3359⟩,⟨⟨Z580,Z5122,Z580,Z580⟩,⟨(R u93 Z1491 93),Z6154,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2531 49),Z7352,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4200,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,(R (R (R Z5401 u20 20) u62 62) u126 126),Z985,Z985⟩,⟨(R u35 Z1820 35),Z6396,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u120 Z2880 120)⟩,⟨⟨Z281,(R Z4773 u72 72),Z281,Z281⟩,⟨Z1193,Z5654,Z1193,Z1193⟩,⟨Z2150,Z6620,Z2150,Z2150⟩,(R u124 Z3100 124)⟩,⟨⟨Z499,(R Z4943 u20 20),Z499,Z499⟩,⟨Z1407,Z6038,Z1407,Z1407⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6867,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3437⟩,⟨⟨(R Z614 u80 80),(R (R Z5198 u20 20) u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),Z6208,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2579 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3724⟩⟩,⟨⟨⟨Z88,Z4316,Z88,Z88⟩,⟨Z1039,(R (R Z5462 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1837,Z6440,Z1837,Z1837⟩,Z2946⟩,⟨⟨(R u39 Z320 39),(R Z4808 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1286 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2188 u110 110),Z6662,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3261⟩,⟨⟨Z529,Z4986,Z529,Z529⟩,⟨Z1442,Z6074,Z1442,Z1442⟩,⟨Z2478,Z7021,Z2478,Z2478⟩,Z3505⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5256 u62 62) u126 126),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1569 29),Z6266,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7470 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3797⟩⟩,⟨⟨⟨Z141,(R Z4553 u100 100),Z141,Z141⟩,⟨Z1098,Z5526,Z1098,Z1098⟩,⟨Z1966,(R Z6484 u88 88),Z1966,Z1966⟩,(R Z3023 u60 60)⟩,⟨⟨Z366,(R Z4850 u72 72),Z366,Z366⟩,⟨Z1341,(R (R Z5852 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2246,Z6762,Z2246,Z2246⟩,Z3317⟩,⟨⟨Z556,Z5061,Z556,Z556⟩,⟨(R u124 Z1459 124),(R (R Z6112 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2510 113),Z7130,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5318 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z6310 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2734,Z7617,Z2734,Z2734⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4041 u62 62) u72 72) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R (R Z5361 u20 20) u62 62) u126 126),Z936,Z936⟩,⟨(R Z1736 u33 33),Z6358,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u120 Z2822 120),Z7807,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4741 u72 72) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨Z2045,Z6556,Z2045,Z2045⟩,(R u124 Z3088 124)⟩,⟨⟨Z472,Z4922,Z472,Z472⟩,⟨Z1370,Z6006,Z1370,Z1370⟩,⟨(R u109 Z2319 109),(R Z6828 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3378⟩,⟨⟨(R Z588 u16 16),Z5143,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4254 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R (R (R Z5417 u20 20) u62 62) u126 126),Z1018,Z1018⟩,⟨(R u35 Z1824 35),Z6408,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z292,(R (R Z4784 u20 20) u72 72),Z292,Z292⟩,⟨(R Z1197 u88 88),(R Z5671 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2164,Z6628,Z2164,Z2164⟩,(R u124 Z3104 124)⟩,⟨⟨Z504,(R Z4951 u20 20),Z504,Z504⟩,⟨Z1411,Z6046,Z1411,Z1411⟩,⟨(R u109 Z2411 109),Z6880,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z6224,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2590 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z4332 u100 100),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u29 Z1044 29),Z5474,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R Z6454 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4817 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z6680,Z2199,Z2199⟩,(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨Z541,(R (R Z5000 u62 62) u126 126),Z541,Z541⟩,⟨Z1447,Z6082,Z1447,Z1447⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z7068 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3536⟩,⟨⟨Z767,Z5279,Z767,Z767⟩,⟨(R u93 Z1583 93),Z6276,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7478 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3813⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4568 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1111,Z5537,Z1111,Z1111⟩,⟨(R Z1974 u110 110),Z6504,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z375 u16 16),(R (R Z4862 u72 72) u100 100),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1345,Z5954,Z1345,Z1345⟩,⟨Z2255,Z6772,Z2255,Z2255⟩,Z3324⟩,⟨⟨Z560,(R Z5075 u20 20),Z560,Z560⟩,⟨(R u29 Z1470 29),Z6120,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2515 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩,⟨⟨(R Z904 u20 20),(R Z5329 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1631 u16 16),(R (R Z6322 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7638 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4084 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,(R Z5368 u20 20),Z968,Z968⟩,⟨(R Z1759 u100 100),Z6376,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u120 Z2867 120),Z7831,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z255,(R Z4750 u72 72),Z255,Z255⟩,⟨Z1161,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1161,Z1161⟩,⟨(R u109 Z2110 109),Z6604,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3092 124)⟩,⟨⟨Z486,(R (R Z4935 u62 62) u126 126),Z486,Z486⟩,⟨Z1381,Z6014,Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z6841,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3397⟩,⟨⟨Z595,Z5160,Z595,Z595⟩,⟨(R u93 Z1499 93),Z6184,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4266 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R (R Z5429 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u35 Z1828 35),Z6420,(R u35 Z1828 35),(R u35 Z1828 35)⟩,Z2893⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4789 u20 20) u72 72) u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1204,(R (R Z5691 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2176,Z6644,Z2176,Z2176⟩,Z3211⟩,⟨⟨Z509,(R (R Z4964 u62 62) u126 126),Z509,Z509⟩,⟨Z1416,(R Z6054 u88 88),Z1416,Z1416⟩,⟨(R u109 Z2424 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3488⟩,⟨⟨Z671,Z5230,Z671,Z671⟩,⟨(R u29 Z1555 29),Z6242,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4382 u100 100),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u93 Z1070 93),Z5489,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z6466 u88 88),Z1940,Z1940⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z352 u103 103),(R Z4825 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1322,Z1322⟩,⟨(R Z2237 u99 99),(R (R Z6716 u16 16) u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u124 Z3297 124)⟩,⟨⟨Z545,(R (R (R Z5019 u62 62) u100 100) u126 126),Z545,Z545⟩,⟨Z1451,Z6090,Z1451,Z1451⟩,⟨(R u49 Z2492 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3545⟩,⟨⟨(R Z773 u80 80),(R (R Z5305 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 Z2667 120),(R (R Z7487 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3823⟩⟩,⟨⟨⟨Z175,(R (R Z4668 u62 62) u126 126),Z175,Z175⟩,⟨Z1119,Z5552,Z1119,Z1119⟩,⟨(R u39 (R u35 Z1984 35) 39),Z6520,(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,(R (R Z5970 u16 16) u80 80),Z1351,Z1351⟩,⟨(R Z2266 u60 60),(R (R Z6783 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3335⟩,⟨⟨Z564,(R Z5081 u20 20),Z564,Z564⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6130,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2523 49),Z7291,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨Z908,(R Z5339 u20 20),Z908,Z908⟩,⟨(R Z1655 u80 80),(R (R Z6330 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 Z2772 120),(R Z7646 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26713 ok26713)
